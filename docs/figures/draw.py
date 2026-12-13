"""Draw the closed-face distance example and the interior sharpness family."""

from io import StringIO
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Polygon
import numpy as np


HERE = Path(__file__).resolve().parent
INK = "#183038"
MUTED = "#51676c"
EDGE = "#71868c"
GRID = "#dce8e7"
TEAL = "#107769"
FILL = "#d9eeea"
AMBER = "#ab5122"

plt.rcParams.update({
    "font.family": "DejaVu Sans",
    "font.size": 11,
    "mathtext.fontset": "dejavusans",
    "text.color": INK,
    "axes.labelcolor": INK,
    "axes.titleweight": "normal",
    "axes.titlesize": 13,
    "axes.titlecolor": INK,
    "xtick.color": MUTED,
    "ytick.color": MUTED,
    "svg.hashsalt": "shields-kazarinoff",
})


def orthographic(points, tilt, height):
    """Project onto an orthonormal frame for an oblique view of the base."""
    azimuth, elevation = np.deg2rad([tilt, height])
    right = [np.cos(azimuth), -np.sin(azimuth), 0]
    up = [
        np.sin(elevation) * np.sin(azimuth),
        np.sin(elevation) * np.cos(azimuth),
        np.cos(elevation),
    ]
    return np.asarray(points) @ np.array([right, up]).T


def segment(ax, start, end, **style):
    ax.plot(*np.array([start, end]).T, solid_capstyle="round", **style)


def point(ax, position, label, offset, color=INK, size=27):
    ax.scatter(*position, s=size, c=color, zorder=7, edgecolors="white", linewidths=0.7)
    ax.annotate(
        label, position, xytext=offset, textcoords="offset points",
        color=color, ha="center", va="center", zorder=8,
    )


def panel(ax, title):
    ax.set_title(title, pad=12)
    ax.set_aspect("equal", adjustable="box")
    ax.set_axis_off()


def save(fig, name):
    fig.get_layout_engine().set(h_pad=0.12, w_pad=0.12)
    svg = StringIO()
    fig.savefig(svg, format="svg", facecolor="white", metadata={"Date": None})
    lines = svg.getvalue().splitlines()
    (HERE / f"{name}.svg").write_text("\n".join(line.rstrip() for line in lines) + "\n")


def closed_face_distance():
    vertices = np.array([[0, 0, 0], [2, 0, 0], [0.2, 1.3, 0], [1, -1.4, 1.5]])
    p = np.array([0.20, 0.24, 0.12, 0.44]) @ vertices
    h = np.array([p[0], p[1], 0])
    q = np.array([p[0], 0, 0])
    a, b, c, d, p_view, h_view, q_view = orthographic(
        np.vstack([vertices, p, h, q]), tilt=28, height=36,
    )
    fig, (tetra, section) = plt.subplots(
        1, 2, figsize=(9.2, 3.4), gridspec_kw={"width_ratios": [1.15, 1]},
        layout="constrained",
    )

    panel(tetra, r"Tetrahedron with face $F=ABC$")
    plane = np.array([[-0.12, -0.68, 0], [2.12, -0.68, 0],
                      [2.12, 1.43, 0], [-0.12, 1.43, 0]])
    tetra.add_patch(Polygon(orthographic(plane, 28, 36), facecolor="#f1f6f6",
                            edgecolor=GRID, linewidth=0.9))
    tetra.add_patch(Polygon([a, b, c], facecolor=FILL, edgecolor=TEAL, linewidth=1.5))
    for vertex in (a, b, c):
        segment(tetra, vertex, d, color=EDGE, lw=1.1)
    segment(tetra, p_view, h_view, color=AMBER, lw=1.6, linestyle="--", zorder=4)
    segment(tetra, p_view, q_view, color=TEAL, lw=2, zorder=5)
    for position, label, offset in [(a, "A", (-10, -8)), (b, "B", (9, -5)),
                                    (c, "C", (-7, 9)), (d, "D", (8, 10))]:
        point(tetra, position, rf"$ {label} $", offset)
    point(tetra, p_view, r"$P$", (-11, 5), size=36)
    point(tetra, h_view, r"$H$", (-1, -10), AMBER)
    point(tetra, q_view, r"$Q$", (-11, -7), TEAL)
    tetra.set(xlim=(-0.95, 2.33), ylim=(-0.62, 1.34))

    panel(section, r"Section perpendicular to $AB$")
    h_y, p_z = p[1], p[2]
    # At this abscissa the other endpoint of the section of F is on BC.
    side_y = vertices[2, 1] * (2 - p[0]) / (2 - vertices[2, 0])
    segment(section, (-0.92, 0), (1.03, 0), color=EDGE, lw=1.3, linestyle=":")
    segment(section, (0, 0), (side_y, 0), color=TEAL, lw=3.0)
    segment(section, (h_y, p_z), (h_y, 0), color=AMBER, lw=1.8, linestyle="--")
    segment(section, (h_y, p_z), (0, 0), color=TEAL, lw=2.0)
    section.plot([h_y, h_y + 0.08, h_y + 0.08], [0.08, 0.08, 0],
                 color=AMBER, lw=1)
    point(section, (h_y, p_z), r"$P$", (-2, 12), size=36)
    point(section, (h_y, 0), r"$H$", (-1, -12), AMBER)
    point(section, (0, 0), r"$Q$", (0, -12), TEAL)
    section.text(-0.69, 0.32, r"$|PH|$", color=AMBER, ha="center")
    section.text(-0.02, 0.38, r"$|PQ|$", color=TEAL, ha="center")
    section.text(0.46, 0.10, r"closed face $F$", color=TEAL, ha="center")
    section.text(0.30, -0.31, r"$\mathrm{aff}\,F$", color=MUTED, ha="center")
    section.set(xlim=(-1.04, 1.06), ylim=(-0.43, 0.94))
    save(fig, "closed-face-distance")
    paper_figures = HERE.parent / "paper" / "figures"
    paper_figures.mkdir(exist_ok=True)
    fig.savefig(paper_figures / "closed-face-distance.pdf", facecolor="white",
                metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


def sharpness_ratio(epsilon):
    """Exact distance-sum formula for the interior point at 0 < epsilon < 1."""
    vertex_sum = 2 * (np.sqrt(1 + epsilon**4) + np.sqrt((1 - epsilon**2)**2 + epsilon**2))
    face_sum = np.sqrt(2) * (1 - epsilon**2) + 2 * epsilon**3 / np.sqrt(1 + epsilon**2)
    return vertex_sum / face_sum


def sharpness_family():
    fig, (wide, thin, chart) = plt.subplots(
        1, 3, figsize=(10.5, 3.45), gridspec_kw={"width_ratios": [1, 1, 1.65]},
        layout="constrained",
    )
    for ax, epsilon in [(wide, 0.65), (thin, 0.20)]:
        panel(ax, rf"$\varepsilon={epsilon:g}$")
        a, b, c, d, p = orthographic(
            [[-1, 0, 0], [1, 0, 0], [0, 1, epsilon], [0, 1, -epsilon], [0, epsilon**2, 0]],
            tilt=30, height=37,
        )
        ax.add_patch(Polygon([a, b, c], facecolor=FILL, edgecolor="none", alpha=0.85))
        ax.add_patch(Polygon([a, b, d], facecolor="#eef4f5", edgecolor="none", alpha=0.72))
        for v, w in [(a, b), (a, c), (b, c), (a, d), (b, d)]:
            segment(ax, v, w, color=EDGE, lw=1.25)
        segment(ax, c, d, color=TEAL, lw=2.5)
        for position, label, offset in [(a, "A", (-8, -10)), (b, "B", (8, -6)),
                                        (c, "C", (-10, 8)), (d, "D", (-11, -7))]:
            point(ax, position, rf"$ {label} $", offset)
        point(ax, p, r"$P_\varepsilon$", (7, 13), AMBER, 36)
        ax.set(xlim=(-1.22, 1.14), ylim=(-0.51, 1.25))

    chart.set_title("Distance ratio at the interior point", pad=12)
    epsilon = np.linspace(0.001, 0.8, 401)
    chart.plot(epsilon, sharpness_ratio(epsilon), color=TEAL, lw=2.4)
    chart.scatter([0.20, 0.65], sharpness_ratio(np.array([0.20, 0.65])),
                  color=AMBER, s=31, zorder=5, edgecolors="white", linewidths=0.6)
    limit = 2 * np.sqrt(2)
    chart.axhline(limit, color=MUTED, linestyle="--", linewidth=1)
    chart.annotate(r"$2\sqrt{2}$", (0.79, limit), xytext=(0, -8),
                   textcoords="offset points", color=MUTED, ha="right", va="top")
    chart.set(xlim=(0, 0.8), ylim=(2.78, 3.2), xlabel=r"$\varepsilon$", ylabel=r"$D_0 / D_2$")
    chart.set_xticks([0, 0.2, 0.4, 0.6, 0.8])
    chart.set_yticks([2.9, 3.0, 3.1, 3.2])
    chart.grid(color=GRID, linewidth=0.8)
    chart.set_axisbelow(True)
    chart.spines[["right", "top"]].set_visible(False)
    chart.spines[["left", "bottom"]].set_color(EDGE)
    save(fig, "kazarinoff-sharpness")
    plt.close(fig)


if __name__ == "__main__":
    closed_face_distance()
    sharpness_family()
