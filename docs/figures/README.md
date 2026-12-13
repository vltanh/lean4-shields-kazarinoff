# Figures

The [closed-face diagram](closed-face-distance.svg) uses
$A=(0,0,0)$, $B=(2,0,0)$, $C=(0.2,1.3,0)$, and $D=(1,-1.4,1.5)$.
The barycentric coordinates of $P$ are $(0.20,0.24,0.12,0.44)$. Its
plane foot $H$ has negative $y$, and its closest point $Q$ lies on $AB$.
The cross section is perpendicular to $AB$ through $P$.

The [sharpness diagram](kazarinoff-sharpness.svg) uses
$A=(-1,0,0)$, $B=(1,0,0)$, $C=(0,1,\varepsilon)$, $D=(0,1,-\varepsilon)$,
and $P_\varepsilon=(0,\varepsilon^2,0)$. For $0<\varepsilon<1$, the
orthogonal feet lie in the respective closed faces. The two faces through
$AB$ contribute $\varepsilon^3/\sqrt{1+\varepsilon^2}$ each. The other
two contribute $(1-\varepsilon^2)/\sqrt2$ each. The plotted ratio is

$$
\frac{D_0}{D_2}
=\frac{2\sqrt{1+\varepsilon^4}
+2\sqrt{(1-\varepsilon^2)^2+\varepsilon^2}}
{\sqrt{2}(1-\varepsilon^2)+2\varepsilon^3/\sqrt{1+\varepsilon^2}}.
$$

From the repository root, run `python3 docs/figures/draw.py` with
Matplotlib and NumPy installed to reproduce the SVGs and the
[manuscript figure](../paper/figures/closed-face-distance.pdf).
