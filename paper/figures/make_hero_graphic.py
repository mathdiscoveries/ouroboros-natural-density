#!/usr/bin/env python3
"""Page-1 hero banner, drawn at 1:1 print scale (6.42 in x 1.72 in, 300 DPI).

Four panels: the two shortcut maps (Collatz first, then decimal last-digit),
the orbit of 7 under each (exact integers, logarithmic axis), the pure-kernel
Lean 4 statement proved without linear forms in logarithms, and the boundary
that is not claimed. Every label is at least 8 pt at print size. Writes
hero_graphic.png and hero_graphic.out.
"""
# Standard Library
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
W, H = 6.42, 1.72
NAVY, DARK, GOLD, INK = '#1B4F72', '#163A54', '#B07D0E', '#1A1A1A'
MUTED, TINT, AMBER, PANEL = '#4A5568', '#EDF3F7', '#FDF6E7', '#F2F4F6'
FS = 8.0


def collatz(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def ouro(n):
    return n // 2 if n % 2 == 0 else ((n % 10) * n + 1) // 2


def orbit(step, n, stop):
    out = [n]
    while out[-1] not in stop:
        out.append(step(out[-1]))
    return out


def panel(ax, x0, w, title, fill):
    ax.add_patch(FancyBboxPatch(
        (x0, 0.04), w, 0.92, boxstyle='round,pad=0,rounding_size=0.025',
        linewidth=0.8, edgecolor=NAVY, facecolor=fill, transform=ax.transAxes))
    ax.text(x0 + 0.010, 0.875, title, transform=ax.transAxes,
            fontsize=FS + 0.4, fontweight='bold', color=DARK, va='center',
            ha='left')


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(W, H), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_axis_off()
    gap = 0.008
    widths = [0.228, 0.280, 0.278, 0.174]
    xs, x = [], gap
    for w in widths:
        xs.append(x)
        x += w + gap
    t = ax.transAxes

    # Panel 1: Collatz first, then decimal last-digit
    panel(ax, xs[0], widths[0], '1  Two maps', TINT)
    rows = [(r'even $n\mapsto n/2$', INK),
            (r'Collatz, odd $n$:', NAVY),
            (r'   $n\mapsto(3n+1)/2$', INK),
            (r'Decimal, odd $n$:', GOLD),
            (r'   $n\mapsto(d\,n+1)/2$', INK),
            (r'   $d$ = last digit of $n$', INK)]
    for i, (s, c) in enumerate(rows):
        ax.text(xs[0] + 0.010, 0.735 - 0.122 * i, s, transform=t, fontsize=FS,
                color=c, va='center')

    # Panel 2: orbits of 7
    panel(ax, xs[1], widths[1], '2  Orbits of 7', TINT)
    o_cl = orbit(collatz, 7, {1})
    o_dec = orbit(ouro, 7, {5})
    left = xs[1] + 0.056
    sub = fig.add_axes([left, 0.245, widths[1] - 0.068, 0.515])
    sub.set_facecolor(TINT)
    sub.plot(range(len(o_dec)), o_dec, color=GOLD, linewidth=1.2,
             marker='o', markersize=1.8)
    sub.plot(range(len(o_cl)), o_cl, color=NAVY, linewidth=1.2,
             marker='o', markersize=1.8)
    sub.set_yscale('log')
    sub.set_ylim(0.7, 4000)
    sub.set_xlim(-0.5, len(o_dec) - 0.5)
    sub.set_yticks([1, 10, 100, 1000])
    sub.set_yticklabels(['1', '10', r'$10^2$', r'$10^3$'])
    sub.set_xticks([0, 10, 20])
    sub.tick_params(labelsize=FS, length=2, pad=1.5, colors=INK)
    sub.minorticks_off()
    for side in ('top', 'right'):
        sub.spines[side].set_visible(False)
    for side in ('left', 'bottom'):
        sub.spines[side].set_linewidth(0.6)
    sub.text(12.0, 2.0, 'Collatz', fontsize=FS, color=NAVY, va='center')
    sub.text(1.0, 1500, 'decimal', fontsize=FS, color=GOLD, va='center')
    ax.text(xs[1] + widths[1] / 2 + 0.02, 0.105, 'step $k$', transform=t,
            fontsize=FS, color=INK, va='center', ha='center')

    # Panel 3: pure-kernel Lean 4 result
    panel(ax, xs[2], widths[2], '3  Proved in Lean 4', AMBER)
    rows = [r'for every $f(n)\to+\infty$:',
            r'$\#\{1\leq n\leq N:\ \exists k,$',
            r'$\quad T^k(n)\leq f(n)\}\,/\,N\to 1$',
            r'4/4 raw & shortcut maps',
            r'0 sorry, standard axioms']
    for i, s in enumerate(rows):
        ax.text(xs[2] + 0.010, 0.715 - 0.142 * i, s, transform=t, fontsize=FS,
                color=INK, va='center')

    # Panel 4: open boundary
    panel(ax, xs[3], widths[3], '4  Not claimed', PANEL)
    rows = [(r'a bound $f\equiv C$', INK), ('for almost all $n$;', INK),
            ('every orbit', INK), ('reaching a cycle', INK),
            ('Unsettled', MUTED)]
    for i, (s, c) in enumerate(rows):
        ax.text(xs[3] + 0.010, 0.715 - 0.142 * i, s, transform=t, fontsize=FS,
                color=c, va='center',
                fontstyle='italic' if s == 'Unsettled' else 'normal')

    fig.savefig(HERE / 'hero_graphic.png', dpi=300)
    plt.close(fig)
    receipt = [
        'hero_graphic.png %.3f in x %.3f in at 300 DPI (aspect %.3f)'
        % (W, H, W / H),
        'minimum label size %.1f pt at print scale' % FS,
        'orbit of 7, Collatz shortcut map: %d steps to 1, peak %d: %s'
        % (len(o_cl) - 1, max(o_cl), ' '.join(map(str, o_cl))),
        'orbit of 7, decimal shortcut map: %d steps to 5, peak %d: %s'
        % (len(o_dec) - 1, max(o_dec), ' '.join(map(str, o_dec))),
    ]
    (HERE / 'hero_graphic.out').write_text('\n'.join(receipt) + '\n')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
