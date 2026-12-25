#!/usr/bin/env python3
"""Empirical orbit-descent profiles on 1 <= n <= 10^5 (3.45 in x 2.15 in, 300 DPI).

Single-column quantitative figure comparing the exact first-hit time k <= K to
reach <= 20 for the Collatz shortcut map T_c (max 209 steps) and the decimal
last-digit shortcut map T_d (max 1443 steps) over 1 <= n <= 100000, together
with the exact basin split of T_d (fixed point 1 vs 5-cycle {5, 13, 20, 10})
across N = 10^2, 10^3, 10^4, 10^5. Every plotted curve and count is computed
directly in exact integer arithmetic.
"""
# Standard Library
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
W, H = 7.10, 2.35
NAVY, GOLD, INK, MUTED = '#1B4F72', '#B07D0E', '#1A1A1A', '#4A5568'
GRID = '#D9E2EC'
FS = 8.0


def collatz_shortcut(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def ouro_shortcut(n):
    return n // 2 if n % 2 == 0 else ((n % 10) * n + 1) // 2


def compute_profiles(limit=100000, bound=20):
    """Exact first-hit times to <= bound and exact T_d basin counts."""
    cl_steps = [0] * (limit + 1)
    dc_steps = [0] * (limit + 1)
    for n in range(bound + 1, limit + 1):
        x, k = n, 0
        while x > bound:
            x = collatz_shortcut(x)
            k += 1
        cl_steps[n] = k
        x, k = n, 0
        while x > bound:
            x = ouro_shortcut(x)
            k += 1
        dc_steps[n] = k

    # Basin of T_d: fixed point 1 vs cycle {5, 13, 20, 10}
    cycle = {5, 13, 20, 10}
    basin = [0] * (limit + 1)
    basin[1] = 1
    for c in cycle:
        basin[c] = 5
    for n in range(1, limit + 1):
        if basin[n]:
            continue
        path = []
        x = n
        while x > limit or basin[x] == 0:
            if x <= limit:
                path.append(x)
            x = ouro_shortcut(x)
        b = basin[x]
        for node in path:
            basin[node] = b

    scales = [100, 1000, 10000, 100000]
    basin_counts = {}
    for N in scales:
        c1 = sum(1 for n in range(1, N + 1) if basin[n] == 1)
        basin_counts[N] = (c1, N - c1)
    return cl_steps[1:], dc_steps[1:], basin_counts


def main():
    limit = 100000
    cl_steps, dc_steps, basin_counts = compute_profiles(limit=limit, bound=20)
    cl_max = max(cl_steps)
    dc_max = max(dc_steps)
    assert cl_max == 209 and dc_max == 1443
    assert basin_counts[100000] == (345, 99655)

    # Exact CDFs on 0..dc_max
    cl_hist = [0] * (dc_max + 1)
    dc_hist = [0] * (dc_max + 1)
    for s in cl_steps:
        cl_hist[s] += 1
    for s in dc_steps:
        dc_hist[s] += 1
    cl_cdf, dc_cdf = [], []
    sc = sd = 0
    for k in range(dc_max + 1):
        sc += cl_hist[k]
        sd += dc_hist[k]
        cl_cdf.append(sc / limit)
        dc_cdf.append(sd / limit)

    # Exact quantiles (50%, 90%, 99%)
    def pct(cdf, p):
        for k, v in enumerate(cdf):
            if v >= p:
                return k
        return len(cdf) - 1

    cl_q = (pct(cl_cdf, 0.50), pct(cl_cdf, 0.90), pct(cl_cdf, 0.99), cl_max)
    dc_q = (pct(dc_cdf, 0.50), pct(dc_cdf, 0.90), pct(dc_cdf, 0.99), dc_max)

    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(W, H), dpi=300,
        gridspec_kw={'width_ratios': [1.35, 1.0], 'wspace': 0.28})
    fig.subplots_adjust(left=0.075, right=0.985, top=0.86, bottom=0.22)

    # Panel A: Survival / tail fraction still above 20 after k steps (log y)
    ks_cl = [k for k in range(cl_max + 1) if cl_cdf[k] < 1.0]
    tail_cl = [1.0 - cl_cdf[k] for k in ks_cl]
    ks_dc = [k for k in range(dc_max + 1) if dc_cdf[k] < 1.0]
    tail_dc = [1.0 - dc_cdf[k] for k in ks_dc]

    ax1.plot(ks_dc, tail_dc, color=GOLD, lw=1.6, label=r'Decimal shortcut $T_{\mathrm{d}}$')
    ax1.plot(ks_cl, tail_cl, color=NAVY, lw=1.6, label=r'Collatz shortcut $T_{\mathrm{c}}$')
    ax1.set_yscale('log')
    ax1.set_ylim(5e-6, 1.3)
    ax1.set_xlim(0, 1500)
    ax1.set_yticks([1e-5, 1e-4, 1e-3, 1e-2, 1e-1, 1.0])
    ax1.set_yticklabels([r'$10^{-5}$', r'$10^{-4}$', r'$10^{-3}$',
                         r'$10^{-2}$', r'$10^{-1}$', '1'])
    ax1.set_xlabel(r'shortcut steps $k$', fontsize=FS, color=INK)
    ax1.set_ylabel(r'fraction still $> 20$', fontsize=FS, color=INK)
    ax1.set_title(r'(a) Tail above $20$ on $1 \leq n \leq 10^5$',
                  fontsize=FS + 0.5, fontweight='bold', color=NAVY, loc='left',
                  pad=6)
    ax1.grid(True, which='major', color=GRID, lw=0.5)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)
    ax1.tick_params(labelsize=FS, colors=INK)
    ax1.annotate(f'max {cl_max}', xy=(cl_max, 1e-5), xytext=(310, 3.5e-5),
                 fontsize=FS, color=NAVY,
                 arrowprops=dict(arrowstyle='->', color=NAVY, lw=0.8))
    ax1.annotate(f'max {dc_max}', xy=(dc_max, 1e-5), xytext=(1060, 4.5e-5),
                 fontsize=FS, color=GOLD,
                 arrowprops=dict(arrowstyle='->', color=GOLD, lw=0.8))
    ax1.legend(frameon=False, fontsize=FS, loc='upper right')

    # Panel B: Basin share of fixed point 1 across scales N = 10^2..10^5
    scales = [100, 1000, 10000, 100000]
    labels = [r'$10^2$', r'$10^3$', r'$10^4$', r'$10^5$']
    pct_1 = [100.0 * basin_counts[N][0] / N for N in scales]
    bars = ax2.bar(range(len(scales)), pct_1, width=0.52, color=NAVY,
                   edgecolor='none')
    ax2.set_xticks(range(len(scales)))
    ax2.set_xticklabels(labels)
    ax2.set_ylim(0, max(pct_1) * 1.32)
    ax2.set_xlabel(r'prefix bound $N$', fontsize=FS, color=INK)
    ax2.set_ylabel(r'percent reaching $1$', fontsize=FS, color=INK)
    ax2.set_title(r'(b) $T_{\mathrm{d}}$ basin of $1$ (rest enter $5$-cycle)',
                  fontsize=FS + 0.5, fontweight='bold', color=NAVY, loc='left',
                  pad=6)
    ax2.grid(True, axis='y', color=GRID, lw=0.5)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)
    ax2.tick_params(labelsize=FS, colors=INK)
    for bar, N in zip(bars, scales):
        c1, _ = basin_counts[N]
        ax2.text(bar.get_x() + bar.get_width() / 2, bar.get_height() + 0.45,
                 f'{c1}', ha='center', va='bottom', fontsize=FS, color=INK)

    fig.savefig(HERE / 'orbit_descent_profiles.png', dpi=300)
    plt.close(fig)

    receipt = [
        'orbit_descent_profiles.png %.3f in x %.3f in at 300 DPI' % (W, H),
        'minimum label size %.1f pt at print scale' % FS,
        'Collatz shortcut <= 20 on 1..100000: median %d, p90 %d, p99 %d, max %d'
        % cl_q,
        'decimal shortcut <= 20 on 1..100000: median %d, p90 %d, p99 %d, max %d'
        % dc_q,
    ]
    for N in scales:
        c1, c5 = basin_counts[N]
        receipt.append('decimal basin N=%d: fixed point 1 = %d, 5-cycle = %d'
                       % (N, c1, c5))
    (HERE / 'orbit_descent_profiles.out').write_text('\n'.join(receipt) + '\n')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
