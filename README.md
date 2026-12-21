# The sharp tolerance for three spiral observations

**How far can a pattern move while all three probes still pass?** There is an exact range in which a small reading forces a small displacement from a period. At its endpoint a second, distant alignment passes all three tests.

A slope $k$ gives lines $y=k(t+2\pi m)$ for all integers $m$. The horizontal coordinate is angle in radians and the vertical coordinate is log radius. At each site take the second smallest perpendicular distance to the four line families with slopes $1/2,3/4,1,5/4$. Add a common displacement to $(0,0)$, $(\pi,15\pi/4)$ and $(0,2\pi)$. Each site passes when at least two families are within $\varepsilon$.

## The shape of the uncertainty

Write $c=2\pi/(4\sqrt{5}+15+\sqrt{41})\approx0.207042$. For $0\le\varepsilon<c$, a shift passes exactly when one can subtract a period $(2\pi m,30\pi n)$ and obtain a displacement $(x,z)$ satisfying **all four** inequalities

$$
|z-kx|\le\varepsilon\sqrt{1+k^2}
\qquad(k=1/2,3/4,1,5/4).
$$

Each inequality gives a strip. Their intersection is a polygon. The proof first assigns nearby windings using the two offset probes. Below the cutoff, the bounds force exact integer relations among these windings. One common period then works for the whole triple.

| Coordinate | Sharp bound | Example at $\varepsilon=0.1$ |
|---|---|---:|
| Absolute angle error | $(2\sqrt5+\sqrt{41})\varepsilon/3$ | 0.36251 radians |
| Absolute log-radius error | $(5\sqrt5+\sqrt{41})\varepsilon/6$ | 0.29306 |

A single vertex attains both bounds. At $\varepsilon=c$ the shift

$$
\left(17\pi+(2\sqrt5+5)c,\quad 69\pi/4+(3\sqrt5+5)c/2\right)
$$

passes all three probes. Its angular distance from every period is larger than the first bound. This proves the endpoint matters even though all three comparisons allow equality.

## What Lean checks

- `ElasticSpiral.Robust.sharp_geometry` characterizes the entire set of accepted translations below the cutoff.
- `ElasticSpiral.Robust.full_bounds` bounds both coordinate errors relative to the same lattice point.
- `ElasticSpiral.Robust.full_sharp` exhibits one accepted shift attaining both factors for each nonnegative subcritical tolerance.
- `ElasticSpiral.Robust.cutoff_failure` constructs a shift at the cutoff violating the angular guarantee for every lattice point.

The accuracy parameter bounds the second distance at each specified site. Distances are Euclidean in the angle and log-radius chart. The assertion concerns this triple and these slopes. There is no assumption of random noise or independent errors and no claim of optimality over probe triples.

[Read the independent statements](Challenge.lean) · [Inspect the proofs](Solution.lean) · [Review the comparison](comparator.json)

## Reproduce

The project pins Lean and Mathlib v4.37.1. From a fresh checkout with elan installed, run the following commands. The cache step is optional.

```sh
lake exe cache get
lake build Challenge Solution
lake comparator
```

Comparator uses Linux and bubblewrap. The deliberate `sorry` placeholders in the independent Challenge mark the statements to compare. The Solution and its proof dependencies have no holes. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Origin

This result appears in *Elastic Spiral II* by Cassandra Gustafson (Elastic_Spiral_02.pdf, p. 4, “Finite precision at sites 0, 45 and 24”, 19 December 2026). The private source is cited for provenance. This repository contains the full definitions and proofs needed to read and check the claims.

Cassandra Gustafson directed the work in natural language. AI systems developed the mathematical arguments and generated the Lean statements, proofs, examples and exposition. The work has had no independent human peer review. Historical priority remains open. See [sources and methods](formalization.yaml).

[Apache License 2.0](LICENSE)
