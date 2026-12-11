#!/usr/bin/env python3
"""Extract the four-corner certificate from the Lean sources.

    python3 extract_leaves.py Conjectures/NoThreeInLine/DensityGain leaves.txt

NOT part of the Lean proof.  The script reads CornerRegion00.lean ...
CornerRegion55.lean as text and writes, for every leaf box,

    level ix iy n k
    lo len ll lr ul ur        (k lines, one per kernel-evaluated block)

where n is the number of slope bins of the leaf, the block covers the bins
lo .. lo+len-1, and ll lr ul ur are the four integers stored in the proof
(the block sums at the lower left, lower right, upper left and upper right
vertex).  It also checks that the leaves cover every cell (i, j), i <= j, of
the 6 x 6 pattern: a box is covered if it is a leaf, lies below the diagonal,
or has four covered children.  `fourcorner replay leaves.txt` recomputes the
integers.
"""
import collections
import glob
import os
import re
import sys

LEAF = re.compile(
    r"private theorem \w+ : check leaf \d+ ⟨(\d+),(\d+),(\d+)⟩ = true :=\s*"
    r"from_blocks _ (\d+) _ \(by decide\) \(by decide\) \(by decide\)\s*(.*?)\s*\(by decide\)\s*(?=\n\s*\n|\Z)",
    re.S)
TOKEN = re.compile(r"\(stitch (\d+) (\d+)|\(chunk ⟨(\d+),(\d+),(\d+),(\d+)⟩ \(by decide \+kernel\)\)|(\))")


def blocks_of(term, n):
    """Flatten the stitch tree of one leaf into (lo, len, four integers)."""
    tokens = TOKEN.findall(term)
    pos = 0
    out = []

    def parse(lo, length):
        nonlocal pos
        left, right, a, b, c, d, close = tokens[pos]
        pos += 1
        if left:                                   # (stitch n m  <term> <term>)
            assert int(left) + int(right) == length, "stitch lengths do not add up"
            parse(lo, int(left))
            parse(lo + int(left), int(right))
            assert tokens[pos][6] == ")"
            pos += 1
        else:                                      # (chunk ⟨..⟩ (by decide +kernel))
            assert a, "unexpected token"
            out.append((lo, length, a, b, c, d))

    parse(0, n)
    assert pos == len(tokens), "trailing tokens"
    return out


def main(source_dir, out_path):
    leaves = {}
    counts = collections.Counter()
    for path in sorted(glob.glob(os.path.join(source_dir, "CornerRegion[0-9][0-9].lean"))):
        text = open(path, encoding="utf-8").read().replace("\r", "")
        counts["files"] += 1
        counts["combine"] += len(re.findall(r":= combine _", text))
        counts["pruned"] += len(re.findall(r":= check_of_pruning", text))
        counts["kernel"] += len(re.findall(r"by decide \+kernel", text))
        for m in LEAF.finditer(text):
            level, ix, iy, n = (int(g) for g in m.groups()[:4])
            assert (level, ix, iy) not in leaves
            assert level <= 11 and 0 < n < 32769 and ix <= iy < 6 * 2 ** level
            leaves[(level, ix, iy)] = (n, blocks_of(m.group(5), n))

    def covered(level, ix, iy):
        if iy < ix or (level, ix, iy) in leaves:
            return True
        return level < 11 and all(covered(level + 1, 2 * ix + a, 2 * iy + c) for a in (0, 1) for c in (0, 1))

    missing = [(i, j) for i in range(6) for j in range(i, 6) if not covered(0, i, j)]
    with open(out_path, "w") as out:
        for (level, ix, iy), (n, blocks) in sorted(leaves.items()):
            out.write(f"{level} {ix} {iy} {n} {len(blocks)}\n")
            for block in blocks:
                out.write(" ".join(str(t) for t in block) + "\n")

    bins = sorted(n for n, _ in leaves.values())
    lengths = collections.Counter(b[1] for _, blocks in leaves.values() for b in blocks)
    by_level = collections.Counter(level for level, _, _ in leaves)
    bins_by_level = collections.Counter()
    for (level, _, _), (n, _) in leaves.items():
        bins_by_level[level] += n
    print("files", counts["files"], " leaves", len(leaves), " blocks", sum(lengths.values()),
          " kernel evaluations", counts["kernel"], " combine nodes", counts["combine"],
          " boxes below the diagonal", counts["pruned"])
    print("slope bins: total", sum(bins), " smallest", bins[0], " median", bins[len(bins) // 2], " largest", bins[-1])
    print("leaves by level", dict(sorted(by_level.items())))
    print("slope bins by level", dict(sorted(bins_by_level.items())))
    print("block lengths", dict(sorted(lengths.items())))
    print("roots not covered:", missing if missing else "none")
    return 1 if missing else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
