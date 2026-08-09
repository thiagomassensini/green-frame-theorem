# Concrete finite sections and limit boundary

The finite-section layer uses literal coordinate masks in the same ambient
state and coefficient spaces as the infinite operator. Its exact results are
uniform finite bounds and strong convergence of the unnormalized analysis,
the normalized Parseval analysis, and the ambient Poisson operators.

## Literal masks

Let `P_N = stateCoordinateCutoff N`. It retains the state coordinates

```text
n <= N.
```

Let `Q_N = concreteCoefficientCutoff N`. It keeps the seed and retains each
residual, depth-one, and bulk row only when both

```text
event number <= N,
physical base <= N.
```

Both masks are contractive and idempotent. Their ranges are identified with
the corresponding finite-support submodules, and the retained index types are
finite. At a retained state coordinate, every nonzero camera automatically
has physical base at most `N` because active bases divide the coordinate.

Define the common-space section literally by

```text
S_N = Q_N T P_N
    = concreteEmbeddedFiniteAnalysis omega N.
```

The bundled finite-domain map is the restriction of `S_N` to
`H_N = range(P_N) = FiniteState N`.

## Uniform bounds: `ABGF-FS-001`

For every `f` in `H_N`, the concrete section retains the full seed-residual
analysis needed for the lower bound, while `Q_N` remains contractive for the
upper bound. Therefore

```text
(1/2) * ||f||^2 <= ||S_N f||^2 <= C_F * ||f||^2,
C_F = 1 + C_G,
```

uniformly in `N`. The statement is proved both for the embedded map and the
bundled `H_N` operator. It is stronger than pointwise numerical invertibility
of each finite matrix.

Registry evidence is:

- `GF-476 GreenFrame.Concrete.stateCoordinateCutoff_range`;
- `GF-474 GreenFrame.Concrete.concreteEmbeddedFiniteAnalysis_norm_sq_bounds`;
- `GF-475 GreenFrame.Concrete.concreteFiniteAnalysisOperator_norm_sq_bounds`.

## Strong analysis limit: `ABGF-FS-002`

The state and coefficient masks converge pointwise to the identity in their
respective `l2` spaces. The standard two-term estimate then gives, for every
state `f`,

```text
S_N f = Q_N T P_N f -> T f.
```

This exact common-space theorem is
`GF-493 GreenFrame.Concrete.concreteEmbeddedFiniteAnalysis_tendsto`.

## Normalized limit: `ABGF-FS-003`

To avoid a kernel on the complement of `H_N`, define the common-space finite
frame extension

```text
Fhat_N
  = frameOperator(S_N) + (1 - P_N)
  = extendedFiniteFrameOperator omega N.
```

Its CFC inverse square root and the embedded normalized analysis are

```text
R_N = CFC.rpow(Fhat_N, -1/2),
V_N = S_N R_N.
```

In this row, `V_N` means exactly this common-space composition.

The extended operators share the spectral interval

```text
[1/2, finiteFrameSpectralUpper omega].
```

Self-adjointness of the coordinate masks gives strong convergence of both
`S_N` and `S_N†`. Polynomial strong convergence follows by induction, and
Weierstrass approximation upgrades it to continuous real CFC functions on
that interval. Therefore

```text
R_N f -> F^(-1/2) f,
V_N f -> V f.
```

Registry evidence is:

- `GF-505 GreenFrame.Concrete.cfc_strong_tendsto_of_common_bounds`;
- `GF-508 GreenFrame.Concrete.extendedFiniteInverseSqrt_tendsto`;
- `GF-509 GreenFrame.Concrete.concreteEmbeddedCanonicalAnalysis_tendsto`.

## Finite-Poisson limit: `ABGF-FS-004`

Let `A_N` and `D_N` be the external and bulk components of `S_N`. The raw
external Gram has the expected kernel on the discarded state coordinates, so
define its common-space extension and the finite Poisson operator by

```text
GhatE_N = A_N† A_N + (1 - P_N),
M_N = D_N GhatE_N^(-1) A_N†.
```

The retained seed-residual rows give the same lower endpoint `1/2`, so the
inverse norms are uniformly at most `2`. The finite maps satisfy the exact
coherent identity

```text
M_N A_N = D_N.
```

The strong CFC theorem applied to `t -> t^(-1)` proves convergence of the
extended external-Gram inverses. Strong convergence of the three factors then
gives

```text
M_N y -> ambientPoisson (concreteAnalysisOperator omega) y.
```

The proof also verifies that Parseval normalization does not alter the
ambient Poisson map: the two inverse-square-root factors cancel from the
external pseudoinverse formula.

Registry evidence is:

- `GF-510 GreenFrame.Concrete.concreteEmbeddedFinitePoisson_intertwining`;
- `GF-511 GreenFrame.Concrete.concreteEmbeddedFinitePoisson_tendsto`.

## Status summary

| Claim | Status | Evidence or boundary |
|---|---|---|
| `ABGF-FS-001` | `KERNEL_CHECKED` | `GF-474`, `GF-475`, `GF-476` |
| `ABGF-FS-002` | `KERNEL_CHECKED` | `GF-493` |
| `ABGF-FS-003` | `KERNEL_CHECKED` | `GF-508`, `GF-509` |
| `ABGF-FS-004` | `KERNEL_CHECKED` | `GF-510`, `GF-511` |

As everywhere in the repository, the statuses become release evidence only
through the exact-SHA registry, named axiom report, and release audit.
