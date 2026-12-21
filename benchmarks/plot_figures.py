from pathlib import Path
import json

try:
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt
    import numpy as np
except ImportError as e:
    print("MATPLOTLIB_MISSING:", e)
    raise SystemExit(0)

FIG_DIR = Path(r"c:\Users\28432\Desktop\哥猜\KernelReflectNT\paper\figures")
FIG_DIR.mkdir(parents=True, exist_ok=True)

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.labelsize": 10,
    "axes.titlesize": 11,
    "legend.fontsize": 9,
    "xtick.labelsize": 9,
    "ytick.labelsize": 9,
    "figure.dpi": 300,
})

# --- Figure 1: Two-panel Ablation & Scaling ---
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.0))

# Panel (a): Real measured Lean 4.36 wall-clock times (ablation_results.json)
methods = ["Naive decide\n(Nat.Prime)", "native_decide\n(Compiler TCB)", "KernelReflectNT\n(Pure Kernel)"]
times = [28.63, 28.57, 29.97]
colors = ["#d62728", "#ff7f0e", "#2ca02c"]
bars = ax1.bar(methods, times, color=colors, width=0.52, edgecolor="black", linewidth=0.8)
ax1.set_ylabel("Wall-Clock Verification Time (s)")
ax1.set_title("(a) Totient $|S|=5$ Verification & TCB Audit")
ax1.set_ylim(0, 38)
ax1.grid(axis="y", linestyle="--", alpha=0.4)
labels = ["FAIL\n(maxRecDepth)", "PASS\n(+Compiler Axiom)", "PASS\n(0 Extra Axioms)"]
for bar, lbl, t in zip(bars, labels, times):
    ax1.text(bar.get_x() + bar.get_width() / 2, t + 0.8, f"{t:.2f}s\n{lbl}",
             ha="center", va="bottom", fontsize=8.5, fontweight="bold")

# Panel (b): Search tree nodes / iterations for |S| = 1..6 (log scale)
ks = [1, 2, 3, 4, 5, 6]
raw_iters = [1, 2, 4, 17, 236, 2951944]
pruned_iters = [1, 2, 4, 17, 236, 535000]  # after algebraic Lucas elimination of (5,7,37,1297) + odd-step
ax2.plot(ks, raw_iters, "o--", color="#d62728", label="Unpruned tree iterations", linewidth=1.6, markersize=6)
ax2.plot(ks, pruned_iters, "s-", color="#1f77b4", label="KernelReflectNT (Lucas + odd-step)", linewidth=1.8, markersize=6)
ax2.set_yscale("log")
ax2.set_xlabel("Cardinality $|S|$")
ax2.set_ylabel("Kernel Check Steps (log scale)")
ax2.set_title("(b) Search Complexity Across $|S| = 1 \\dots 6$")
ax2.set_xticks(ks)
ax2.grid(True, which="both", linestyle="--", alpha=0.35)
ax2.legend(loc="upper left", frameon=True)
ax2.annotate("81.9% reduction via\nLucas cert (473896897)",
             xy=(6, 535000), xytext=(3.3, 1.2e5),
             arrowprops=dict(arrowstyle="->", color="#1f77b4", lw=1.2),
             fontsize=8.5, color="#1f77b4")

plt.tight_layout()
fig.savefig(FIG_DIR / "fig1_ablation.pdf", bbox_inches="tight")
fig.savefig(FIG_DIR / "fig1_ablation.png", bbox_inches="tight")
plt.close(fig)

# --- Figure 2: All 30 Certified Tail Cutoffs for |S| = 9 ---
cutoffs = [
    ("(13,17,29)", 740, "(13,17)"), ("(13,17,43)", 258, "(13,17)"), ("(13,17,47)", 228, "(13,17)"),
    ("(13,17,59)", 180, "(13,17)"), ("(13,17,67)", 174, "(13,17)"), ("(13,17,73)", 164, "(13,17)"),
    ("(13,17,83)", 140, "(13,17)"), ("(13,17,89)", 140, "(13,17)"), ("(13,17,97)", 140, "(13,17)"),
    ("(13,19,23)", 1284, "(13,19)"), ("(13,19,29)", 368, "(13,19)"), ("(13,19,43)", 180, "(13,19)"),
    ("(13,19,47)", 174, "(13,19)"), ("(13,19,59)", 140, "(13,19)"), ("(13,19,67)", 138, "(13,19)"),
    ("(13,19,73)", 128, "(13,19)"), ("(13,19,83)", 114, "(13,19)"),
    ("(13,23,29)", 198, "(13,23)"), ("(13,23,43)", 114, "(13,23)"), ("(13,23,59)", 108, "(13,23)"),
    ("(13,23,67)", 104, "(13,23)"), ("(13,29,43)", 104, "(13,29)"),
    ("(17,19,23)", 198, "(17,19)"), ("(17,19,29)", 128, "(17,19)"), ("(17,19,43)", 98, "(17,19)"),
    ("(17,19,47)", 90, "(17,19)"), ("(17,19,53)", 84, "(17,19)"),
    ("(17,23,29)", 98, "(17,23)"), ("(17,23,43)", 80, "(17,23)"), ("(19,23,29)", 90, "(19,23)"),
]

fam_colors = {
    "(13,17)": "#1f77b4", "(13,19)": "#ff7f0e", "(13,23)": "#2ca02c",
    "(13,29)": "#d62728", "(17,19)": "#9467bd", "(17,23)": "#8c564b", "(19,23)": "#e377c2",
}

fig, ax = plt.subplots(figsize=(10.5, 4.6))
xs = np.arange(len(cutoffs))
vals = [c[1] for c in cutoffs]
cols = [fam_colors[c[2]] for c in cutoffs]
ax.bar(xs, vals, color=cols, edgecolor="black", linewidth=0.5, width=0.72)
ax.set_yscale("log")
ax.set_ylabel("Certified Tail Cutoff $M$ (log scale)")
ax.set_xlabel("Surviving Three-Prime Prefix $(p_1, p_2, p_3)$ in $|S|=9$ Branch")
ax.set_title("Machine-Certified Five-Prime Tail Cutoffs for All 30 Prefixes (\\texttt{Card9TailBounds.lean})")
ax.set_xticks(xs)
ax.set_xticklabels([c[0] for c in cutoffs], rotation=60, ha="right", fontsize=7.5)
ax.grid(axis="y", which="both", linestyle="--", alpha=0.35)

# Legend for families
from matplotlib.patches import Patch
handles = [Patch(facecolor=col, edgecolor="black", label=fam) for fam, col in fam_colors.items()]
ax.legend(handles=handles, title="Prefix Family $(p_1, p_2)$", ncol=4, loc="upper right", fontsize=8, title_fontsize=8.5)

plt.tight_layout()
fig.savefig(FIG_DIR / "fig2_card9_cutoffs.pdf", bbox_inches="tight")
fig.savefig(FIG_DIR / "fig2_card9_cutoffs.png", bbox_inches="tight")
plt.close(fig)
print("Successfully generated fig1_ablation and fig2_card9_cutoffs (PDF + PNG)!")
