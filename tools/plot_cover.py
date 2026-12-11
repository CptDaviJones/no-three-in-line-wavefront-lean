#!/usr/bin/env python3
"""Draw docs/four-corner-cover.png: the boxes of the certificate over an estimate of J.

    python3 tools/extract_leaves.py Conjectures/NoThreeInLine/DensityGain leaves.txt
    ./fourcorner replay leaves.txt leaves.csv
    ./fourcorner scan 1024 1024 0 196608 0 196608 grid.csv
    python3 tools/plot_cover.py grid.csv leaves.csv docs/four-corner-cover.png

NOT part of the Lean proof.  Needs numpy and matplotlib.
"""
import sys

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.collections import PatchCollection
from matplotlib.lines import Line2D
from matplotlib.patches import Rectangle

M = 6 * 32768                      # ticks per side of the board
VMIN, VMAX = 2.5, 3.3              # colour range; 3.3 is the target of the certificate


def main(grid_csv, leaves_csv, out_png):
    # Methods:
    # 1. The four-corner score was evaluated for boxes of one tick at the points of a square
    #    grid with x <= y (fourcorner scan); each value is an upper bound for J at its point.
    # 2. Values for x > y are mirror images, because J(x, y) = J(y, x).
    # 3. Colours start at 2.5; smaller values share the darkest colour.
    # 4. Outlines are the leaf boxes read from the CornerRegion Lean files (extract_leaves.py,
    #    fourcorner replay); they cover the half y >= x and are drawn black or white for contrast.
    # 5. The circle marks the grid point with the largest value.
    g = np.loadtxt(grid_csv, delimiter=",", skiprows=1)
    step = int(np.diff(np.unique(g[:, 0])).min())
    side = M // step
    G = np.full((side, side), np.nan)
    ix, iy = (g[:, 0] // step).astype(int), (g[:, 1] // step).astype(int)
    G[iy, ix] = g[:, 2]
    G[ix, iy] = g[:, 2]
    if np.isnan(G).any():
        sys.exit("the grid does not cover the half x <= y of the board")
    k = int(np.argmax(g[:, 2]))
    leaves = np.loadtxt(leaves_csv, delimiter=",", skiprows=1)

    plt.rcParams.update({
        "font.size": 9, "axes.titlesize": 9, "axes.labelsize": 9, "legend.fontsize": 8,
        "xtick.labelsize": 7, "ytick.labelsize": 7, "axes.titlelocation": "left",
        "legend.frameon": False, "xtick.direction": "out", "ytick.direction": "out",
        "savefig.dpi": 400, "savefig.bbox": "tight"})
    fig, ax = plt.subplots(figsize=(5.2, 4.6))
    cmap = plt.get_cmap("viridis")
    im = ax.imshow(G, origin="lower", extent=(0, 1, 0, 1), cmap=cmap, vmin=VMIN, vmax=VMAX,
                   interpolation="nearest")
    rects, edges, finest = [], [], []
    for level, bx, by, _bins, _bound in leaves:
        w = 2 ** (15 - int(level))
        row = min(side - 1, int((by * w + w / 2) // step))
        col = min(side - 1, int((bx * w + w / 2) // step))
        red, green, blue, _ = cmap((min(max(G[row, col], VMIN), VMAX) - VMIN) / (VMAX - VMIN))
        edges.append("black" if 0.2126 * red + 0.7152 * green + 0.0722 * blue > 0.42 else "white")
        rects.append(Rectangle((bx * w / M, by * w / M), w / M, w / M))
        if level >= 4:
            inside = G[int(by * w) // step: int(by * w + w - 1) // step + 1,
                       int(bx * w) // step: int(bx * w + w - 1) // step + 1]
            finest.append(inside.max())
    ax.add_collection(PatchCollection(rects, facecolor="none", edgecolor=edges, linewidth=0.35))
    ax.plot([g[k, 0] / M], [g[k, 1] / M], marker="o", markersize=5, markerfacecolor="none",
            markeredgecolor="black", markeredgewidth=0.9, linestyle="none")

    ticks = [j / 6 for j in range(7)]
    labels = ["0", "1/6", "1/3", "1/2", "2/3", "5/6", "1"]
    ax.set_xticks(ticks)
    ax.set_yticks(ticks)
    ax.set_xticklabels(labels)
    ax.set_yticklabels(labels)
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    ax.set_aspect("equal")
    ax.set_xlabel("$x$")
    ax.set_ylabel("$y$")
    # the bound in the title is the smallest, over the boxes of levels 4 and 5, of the
    # largest grid value inside the box, rounded down to two decimals
    ax.set_title(f"The finest boxes lie where the estimate of $J$ exceeds {np.floor(min(finest) * 100) / 100:.2f}")
    cbar = fig.colorbar(im, ax=ax, extend="min", fraction=0.046, pad=0.035,
                        ticks=[2.5, 2.7, 2.9, 3.1, 3.3])
    cbar.set_label("upper estimate of $J(p)$")
    cbar.outline.set_linewidth(0.6)
    handles = [
        Line2D([], [], marker="s", markersize=7, markerfacecolor="none", markeredgecolor="black",
               markeredgewidth=0.6, linestyle="none", label="leaf box of the certificate"),
        Line2D([], [], marker="o", markersize=5, markerfacecolor="none", markeredgecolor="black",
               markeredgewidth=0.9, linestyle="none", label="largest estimate on the grid")]
    ax.legend(handles=handles, loc="upper left", bbox_to_anchor=(-0.02, -0.13), ncol=2,
              columnspacing=1.6, handletextpad=0.4)
    fig.savefig(out_png)
    plt.close(fig)
    print(f"{len(leaves)} boxes, grid {side} x {side}, largest grid value {g[k, 2]:.4f} "
          f"at ({g[k, 0] / M:.4f}, {g[k, 1] / M:.4f}); wrote {out_png}")


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit("usage: plot_cover.py grid.csv leaves.csv out.png")
    main(*sys.argv[1:])
