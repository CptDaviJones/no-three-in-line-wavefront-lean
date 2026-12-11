/* fourcorner.c -- stand-alone evaluator for the four-corner angular score.
 *
 * NOT part of the Lean proof.  This is a plain C transcription of the
 * definitions in Conjectures/NoThreeInLine/DensityGain/CornerScore.lean
 * (setup, crossingVec, jumpVec, rayVec, squareVec, block, score), written so
 * that the certificate can be replayed, and new covers searched for, outside
 * Lean.  docs/four-corner-certificate.md explains the mathematics.
 *
 *   cc -O2 -o fourcorner fourcorner.c       (gcc or clang; uses __int128)
 *
 *   fourcorner replay LEAVES [CSV]          recompute every block listed in LEAVES
 *                                           (written by extract_leaves.py)
 *   fourcorner search TARGET [NMAX|paper] [ORDER] [OUT]
 *                                           cover of the board for TARGET
 *   fourcorner scan STEP N [X0 X1 Y0 Y1 [CSV]]
 *                                           scores of boxes of one tick on a grid
 *
 * TARGET is "NUM/DEN" (for example 33/10) or "Jstar", the constant
 * 12678736196647/3865470566400 of Prellberg, arXiv:2612.12629v1, Lemma 5.
 * ORDER is "corner" (the certificate: largest vertex total after the angular
 * sum), "binmax" (ablation: largest vertex value in every slope bin first) or
 * "published" (IntegerRay.score, the integer bound of Prellberg's Appendix A:
 * every term at its own worst corner of the box).  NMAX bounds the number of
 * slope bins the greedy rule may try; "paper" instead uses the fixed rule of
 * the published program, 16 * 2^level bins for a box of that level.
 *
 * Units, as in the Lean source: a cell of the 6 x 6 pattern has side Q = 2^15
 * ticks, the board has side M = 6 Q, and heights are the integers of the
 * pattern (ten times the density).  For a box with N slope bins,
 *
 *     score <= N * peak   certifies   J(p) <= peak / (100 M^2)
 *
 * for every point p of the closed box (CornerProof.energy_of_corner_score).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef long long I;
typedef __int128 W;

enum { Q = 32768, M = 6 * Q };

static const int PATTERN[6][6] = {
    { 0, 27, 28, 23, 22, 19}, {27, 31, 14, 12, 12, 21}, {28, 14,  5,  8, 10, 15},
    {23, 12,  8,  7,  8, 12}, {22, 12, 10,  8,  7, 10}, {19, 21, 15, 12, 10,  9}};

/* floor and ceiling of a/b; every divisor below is positive */
static inline I fdiv(I a, I b) { I q = a / b; return (a % b != 0 && ((a < 0) != (b < 0))) ? q - 1 : q; }
static inline I cdiv(I a, I b) { return -fdiv(-a, b); }

/* IntegerRay.cellHeight: the pattern in the chart reflected by r (columns) and s (rows) */
static inline int cell_height(int r, int s, int i, int j)
{
    return (i < 6 && j < 6) ? PATTERN[r ? 5 - i : i][s ? 5 - j : j] : 0;
}

/* CornerScore.Setup.  Index 0..3 = lower left, lower right, upper left, upper
 * right vertex of the ORIGINAL box; every chart keeps these four labels. */
typedef struct { I xs[4], ys[4], down[4], up[4]; int first_row; } Setup;

static void setup(Setup *p, I x, I y, I w, I N, I a, int axis, int r, int s)
{
    static const int along_x[4] = {0, 1, 0, 1}, along_y[4] = {0, 0, 1, 1};
    I tx = axis ? y : x, ty = axis ? x : y;              /* transposed chart */
    I cr = r ? 0 : M, cs = s ? 0 : M;                    /* the corner in this chart */
    I den = N * N + (a + 1) * (a + 1);
    for (int v = 0; v < 4; v++) {
        I dx = (axis ? along_y[v] : along_x[v]) * w, dy = (axis ? along_x[v] : along_y[v]) * w;
        p->xs[v] = r ? M - tx - dx : tx + dx;
        p->ys[v] = s ? M - ty - dy : ty + dy;
        /* affine lower start of the swept part of the ray, rounded down and up */
        I num = 2 * N * (N * (cr - p->xs[v]) + (s ? a + 1 : a) * (cs - p->ys[v]));
        p->down[v] = p->xs[v] + fdiv(num, den);
        p->up[v]   = p->xs[v] + cdiv(num, den);
    }
    p->first_row = (int)((s ? M - (ty + w) : ty) / Q);
}

static inline I sum4(const I *t) { return (t[0] + t[1]) + (t[2] + t[3]); }

/* CornerScore.betterUpper: keep the candidate whose clipped vertex sum is smaller */
static inline void better_upper(I *cur, const I *next)
{
    I t[4];
    for (int v = 0; v < 4; v++) t[v] = next[v] > 0 ? next[v] : 0;
    if (sum4(t) < sum4(cur)) memcpy(cur, t, sizeof t);
}

/* CornerScore.jumpVec, added into acc: the signed jump (i,j) of one ray */
static void jump_vec(const Setup *p, I N, I a, int i, int j, int r, int s, I *acc)
{
    int old = (j == p->first_row) ? 0 : cell_height(r, s, i, j - 1);
    I c = cell_height(r, s, i, j) - old;
    if (c == 0) return;
    I R = (I)(i + 1) * Q, tail[4], cand[4];
    if (c > 0) {                       /* upper bounds: one common candidate */
        for (int v = 0; v < 4; v++) tail[v] = Q;
        for (int v = 0; v < 4; v++) cand[v] = R - p->xs[v];
        better_upper(tail, cand);
        for (int v = 0; v < 4; v++) cand[v] = R - p->down[v];
        better_upper(tail, cand);
        if (j != p->first_row) {       /* crossing of the line y = j Q, rounded down */
            for (int v = 0; v < 4; v++)
                cand[v] = R - (p->xs[v] + fdiv(N * ((I)j * Q - p->ys[v]), a + 1));
            better_upper(tail, cand);
        }
    } else {                           /* lower bounds: vertexwise minimum, or zero */
        for (int v = 0; v < 4; v++) {
            I t = Q, u = R - p->xs[v], z = R - p->up[v];
            if (u < t) t = u;
            if (z < t) t = z;
            if (j != p->first_row) {   /* crossing rounded up; M when the bin touches slope 0 */
                I cross = (a == 0) ? M : p->xs[v] + cdiv(N * ((I)j * Q - p->ys[v]), a);
                if (R - cross < t) t = R - cross;
            }
            tail[v] = t;
        }
        if (!(sum4(tail) > 0)) tail[0] = tail[1] = tail[2] = tail[3] = 0;   /* takeLower */
    }
    for (int v = 0; v < 4; v++) acc[v] += c * tail[v];
}

/* CornerScore.rayVec, added into out */
static void ray_vec(I x, I y, I w, I N, I a, int axis, int r, int s, I *out)
{
    Setup p;
    setup(&p, x, y, w, N, a, axis, r, s);
    for (int i = 0; i < 6; i++)
        for (int j = p.first_row; j < 7; j++) jump_vec(&p, N, a, i, j, r, s, out);
}

/* IntegerRay.ray for the box (bx, by, d) of the chart, reflected by r and s */
static I published_ray(I bx, I by, I d, I N, I a, int r, int s)
{
    I x = r ? M - (bx + d) : bx, y = s ? M - (by + d) : by;
    I cr = r ? 0 : M, cs = s ? 0 : M;
    I wv = N * (cr - x - d) + (s ? a + 1 : a) * (cs - y - d);
    if (wv < 0) wv = 0;
    I start = x + (2 * N * wv) / (N * N + (a + 1) * (a + 1));
    I first = y / Q, sum = 0;
    for (I i = start / Q; i < 6; i++) {
        I L = start > i * Q ? start : i * Q, R = (i + 1) * Q;
        for (I j = first; j < 7; j++) {
            I old = (j == first) ? 0 : cell_height(r, s, (int)i, (int)j - 1);
            I c = cell_height(r, s, (int)i, (int)j) - old, q, t;
            if (j == first) q = L;
            else if (c > 0) { t = j * Q - (y + d); if (t < 0) t = 0; q = x + (N * t) / (a + 1); }
            else if (a == 0) q = M;
            else { t = j * Q - y; if (t < 0) t = 0; q = x + d + (N * t + a - 1) / a; }
            if (q < L) q = L;
            if (q > R) q = R;
            sum += c * (R - q);
        }
    }
    return sum;
}

enum { ORDER_CORNER = 0, ORDER_BINMAX = 1, ORDER_PUBLISHED = 2 };
static const W CAP = (W)(31LL * M) * (31LL * M);       /* a chord is at most 31/10 */

/* CornerBlocks.block: slope bins lo .. lo+len-1 of the four charts, added into tot */
static void block(I x, I y, I w, I N, I lo, I len, W tot[4], int order)
{
    for (int axis = 0; axis < 2; axis++)
        for (int neg = 1; neg >= 0; neg--)
            for (I a = lo; a < lo + len; a++) {
                if (order == ORDER_PUBLISHED) {               /* IntegerRay.chord, squared */
                    I tx = axis ? y : x, ty = axis ? x : y;
                    I c = published_ray(tx, ty, w, N, a, 0, neg) + published_ray(tx, ty, w, N, a, 1, !neg);
                    if (c > 31LL * M) c = 31LL * M;
                    for (int v = 0; v < 4; v++) tot[v] += (W)c * c;
                    continue;
                }
                I z[4] = {0, 0, 0, 0};
                ray_vec(x, y, w, N, a, axis, 0, neg, z);     /* the two opposite rays */
                ray_vec(x, y, w, N, a, axis, 1, !neg, z);
                if (order == ORDER_CORNER) {                  /* CornerScore.squareVec */
                    W sq[4], s = 0;
                    for (int v = 0; v < 4; v++) { sq[v] = (W)z[v] * z[v]; s += sq[v]; }
                    for (int v = 0; v < 4; v++) tot[v] += (4 * CAP < s) ? CAP : sq[v];
                } else {                                      /* supremum over the box first */
                    I m = 0;
                    for (int v = 0; v < 4; v++) if (z[v] > m) m = z[v];
                    W q = (W)m * m;
                    if (q > CAP) q = CAP;
                    for (int v = 0; v < 4; v++) tot[v] += q;
                }
            }
}

static W max4(const W *t)
{
    W m = t[0];
    for (int v = 1; v < 4; v++) if (t[v] > m) m = t[v];
    return m;
}

/* CornerScore.score */
static W score(I x, I y, I w, I N, int order)
{
    W t[4] = {0, 0, 0, 0};
    block(x, y, w, N, 0, N, t, order);
    return max4(t);
}

static W parse_target(const char *s)
{
    if (!strcmp(s, "Jstar")) return (W)12678736196647LL;
    long long num, den = 1;
    if (sscanf(s, "%lld/%lld", &num, &den) < 1 || den <= 0) { fprintf(stderr, "bad target %s\n", s); exit(2); }
    return (W)num * 100 * M * M / den;
}

/* ------------------------------ replay ----------------------------------- */

static int cmd_replay(const char *path, const char *csv)
{
    FILE *f = fopen(path, "r"), *out = csv ? fopen(csv, "w") : NULL;
    if (!f) { perror(path); return 2; }
    const W peak = (W)330 * M * M;                 /* RegionalWideScores.peak */
    int level, nblocks;
    I ix, iy, n;
    long leaves = 0, blocks = 0, bins = 0, bad = 0, rejected = 0;
    double largest = 0;
    if (out) fprintf(out, "level,ix,iy,bins,bound\n");
    while (fscanf(f, "%d %lld %lld %lld %d", &level, &ix, &iy, &n, &nblocks) == 5) {
        I w = 1LL << (15 - level), covered = 0;
        W tot[4] = {0, 0, 0, 0};
        for (int k = 0; k < nblocks; k++) {
            I lo, len, e[4];
            if (fscanf(f, "%lld %lld %lld %lld %lld %lld", &lo, &len, &e[0], &e[1], &e[2], &e[3]) != 6) return 3;
            W t[4] = {0, 0, 0, 0};
            block(ix * w, iy * w, w, n, lo, len, t, ORDER_CORNER);
            for (int v = 0; v < 4; v++) { if (t[v] != (W)e[v]) bad++; tot[v] += t[v]; }
            if (lo != covered) bad++;
            covered += len;
            blocks++;
        }
        if (covered != n) bad++;
        W m = max4(tot);
        if (m > peak * n) rejected++;
        double bound = (double)m / ((double)n * 100.0 * M * M);
        if (bound > largest) largest = bound;
        if (out) fprintf(out, "%d,%lld,%lld,%lld,%.9f\n", level, ix, iy, n, bound);
        leaves++;
        bins += n;
    }
    printf("leaves %ld  blocks %ld  slope bins %ld\n", leaves, blocks, bins);
    printf("block entries that differ from the Lean source: %ld\n", bad);
    printf("leaves whose largest vertex total exceeds 330 M^2 n: %ld\n", rejected);
    printf("largest certified bound: %.9f\n", largest);
    return bad || rejected;
}

/* ------------------------------ search ----------------------------------- */

static W PEAK;
static int NMAX = 512, ORDER = ORDER_CORNER, PAPER_RULE = 0;
static long n_tested[16], n_leaves[16], n_bins[16], n_split[16], work = 0;
static double worst = 0;
static W top = 0;                                  /* largest accepted ceil(score / n) */
static FILE *cover = NULL;
static const int SCHEDULE[] = {2, 3, 4, 5, 6, 8, 10, 12, 14, 16, 20, 24, 28, 32, 40, 48, 56, 64, 80, 96,
    112, 128, 160, 192, 224, 256, 320, 384, 448, 512, 640, 768, 896, 1024, 1280, 1536, 1792, 2048,
    2560, 3072, 3584, 4096};

/* Greedy rule: try increasing numbers of slope bins and subdivide when the box
 * looks hopeless.  Paper rule: one attempt with 16 * 2^level bins. */
static int search(int level, I ix, I iy)
{
    if (iy < ix) return 1;                         /* below the diagonal: symmetry */
    I w = 1LL << (15 - level), x = ix * w, y = iy * w;
    n_tested[level]++;
    for (unsigned k = 0; k < sizeof SCHEDULE / sizeof *SCHEDULE; k++) {
        int n = PAPER_RULE ? 16 << level : SCHEDULE[k];
        if (!PAPER_RULE && n > NMAX) break;
        W sc = score(x, y, w, n, ORDER);
        double ratio = (double)sc / ((double)PEAK * n);
        work += n;
        if (sc <= PEAK * n) {
            n_leaves[level]++; n_bins[level] += n;
            if (ratio > worst) worst = ratio;
            if ((sc + n - 1) / n > top) top = (sc + n - 1) / n;
            if (cover) fprintf(cover, "%d %lld %lld %d\n", level, ix, iy, n);
            return 1;
        }
        if (PAPER_RULE) break;
        if (level < 11 && ((n >= 32 && ratio > 1.08) || (n >= 128 && ratio > 1.02) || (n >= 256 && ratio > 1.006)))
            break;
    }
    if (level >= 11) { fprintf(stderr, "unresolved box at level %d: %lld %lld\n", level, ix, iy); return 0; }
    n_split[level]++;
    int ok = 1;
    for (int a = 0; a < 2; a++)
        for (int c = 0; c < 2; c++) ok &= search(level + 1, 2 * ix + a, 2 * iy + c);
    return ok;
}

static int cmd_search(int argc, char **argv)
{
    PEAK = parse_target(argv[2]);
    if (argc > 3) { if (!strcmp(argv[3], "paper")) PAPER_RULE = 1; else NMAX = atoi(argv[3]); }
    if (argc > 4 && !strcmp(argv[4], "binmax")) ORDER = ORDER_BINMAX;
    if (argc > 4 && !strcmp(argv[4], "published")) ORDER = ORDER_PUBLISHED;
    if (argc > 5) cover = fopen(argv[5], "w");
    int ok = 1, deepest = 0;
    for (int i = 0; i < 6; i++)
        for (int j = i; j < 6; j++) ok &= search(0, i, j);
    static const char *names[] = {"corner", "binmax", "published"};
    long leaves = 0, bins = 0, split = 0, tested = 0;
    for (int l = 0; l < 12; l++) {
        leaves += n_leaves[l]; bins += n_bins[l]; split += n_split[l]; tested += n_tested[l];
        if (n_leaves[l]) deepest = l;
    }
    if (PAPER_RULE) printf("target %s  order %s  bins 16*2^level  %s\n", argv[2], names[ORDER], ok ? "COVERED" : "FAILED");
    else printf("target %s  order %s  nmax %d  %s\n", argv[2], names[ORDER], NMAX, ok ? "COVERED" : "FAILED");
    printf("leaves %ld  slope bins %ld  subdivided %ld  deepest level %d  largest score/(peak n) %.6f\n",
           leaves, bins, split, deepest, worst);
    printf("boxes tested %ld  bins tried %ld  largest accepted ceil(score/n) %lld\n", tested, work, (long long)top);
    printf("tested by level:");
    for (int l = 0; l <= deepest; l++) printf(" %ld", n_tested[l]);
    printf("\nleaves by level:");
    for (int l = 0; l <= deepest; l++) printf(" %ld", n_leaves[l]);
    printf("\nbins by level:");
    for (int l = 0; l <= deepest; l++) printf(" %ld", n_bins[l]);
    printf("\n");
    if (cover) fclose(cover);
    return !ok;
}

/* ------------------------------- scan ------------------------------------ */

static int cmd_scan(int argc, char **argv)
{
    I step = atoll(argv[2]), N = atoll(argv[3]);
    I x0 = 0, x1 = M, y0 = 0, y1 = M;
    if (argc > 7) { x0 = atoll(argv[4]); x1 = atoll(argv[5]); y0 = atoll(argv[6]); y1 = atoll(argv[7]); }
    FILE *csv = argc > 8 ? fopen(argv[8], "w") : NULL;
    double best = 0;
    I bx = 0, by = 0;
    long points = 0;
    if (csv) fprintf(csv, "x,y,value\n");
    for (I y = y0; y < y1 && y < M; y += step)
        for (I x = x0; x < x1 && x <= y; x += step) {
            double v = (double)score(x, y, 1, N, ORDER_CORNER) / ((double)N * 100.0 * M * M);
            points++;
            if (csv) fprintf(csv, "%lld,%lld,%.6f\n", x, y, v);
            if (v > best) { best = v; bx = x; by = y; }
        }
    if (csv) fclose(csv);
    printf("step %lld  N %lld  points %ld  largest %.6f at x=%lld y=%lld  (%.5f, %.5f)\n",
           step, N, points, best, bx, by, (double)bx / M, (double)by / M);
    return 0;
}

int main(int argc, char **argv)
{
    if (argc >= 3 && !strcmp(argv[1], "replay")) return cmd_replay(argv[2], argc > 3 ? argv[3] : NULL);
    if (argc >= 3 && !strcmp(argv[1], "search")) return cmd_search(argc, argv);
    if (argc >= 4 && !strcmp(argv[1], "scan")) return cmd_scan(argc, argv);
    fprintf(stderr, "usage: fourcorner replay LEAVES [CSV] | search TARGET [NMAX|paper] [ORDER] [OUT] | scan STEP N [X0 X1 Y0 Y1 [CSV]]\n");
    return 1;
}
