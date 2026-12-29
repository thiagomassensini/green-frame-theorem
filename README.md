# Green Frame Theorem

> v2.2.0 evidence is bound to the exact commit, tree and successful seven-gate
> runs recorded in the release audit manifest. Earlier green checkpoints are
> not release evidence.

[![Lean 4.32.0](https://img.shields.io/badge/Lean-4.32.0-blue)](lean-toolchain)
[![Mathlib pinned](https://img.shields.io/badge/Mathlib-pinned-blue)](lake-manifest.json)

This repository formalizes a concrete all-bases carry construction in Lean 4.
Its vertical layer starts from positional depth and canonical log-depth
weights, builds Green and residual coordinates on complex `l2`, and proves
bounded analysis operators with explicit constants. Separate modules construct
the elementary horizontal atlas, the normalized-tower TFVD chart, canonical
Parseval normalization, static Poisson reconstruction and finite sections.
The variable-norm layer proves that positive quadratic metrics preserve raw
zeros, derives the exact positional sigma/time derivative geometry, and
classifies amplitude-to-mass compatibility.

The causal order is fixed: positional carry supplies the mass law $b^{-k}$
before this layer begins. The variable-norm module does not select that mass to
produce $\sigma=1/2$; it proves which fixed energy laws can reproduce the mass
already supplied by the carry geometry. Its declarations and proofs use no
prime predicate, named special function, or special-function identity.
Complex notation is used only as library packaging for the same real
two-coordinate rotation; the Jacobian and energy conclusions are stated on
$\mathbb R^2$.

The authoritative release scope is the conjunction of:

- the public import closure rooted at `GreenFrame.lean`;
- `audit/theorem-registry.json`, `audit/THEOREM_REGISTRY.md`, and
  `GreenFrame/Audit.lean` in identical order;
- the ordered named kernel-axiom report;
- `audit/claim-ledger.json` and `audit/CLAIM_LEDGER.md`, which map every paper
  claim to exact Lean evidence or to an explicit boundary status.

## v2.2 claim surface

The final release contract is 27 = 26 + 1:

- 26 exact concrete claims target `KERNEL_CHECKED`, including the normalized
  finite-section and finite-Poisson strong limits and four variable-norm sigma
  claims;
- the Weyl/Schur layer is `FUTURE_LAYER`.

No claim receives a kernel status until all cited qualified declarations and
their final GF IDs pass the seven gates at the exact release SHA.

## Molecular TFVD extension

The post-v2.2 molecular layer gives the distance-only Green Gram, geometric
observer transport, and exact constant-size scans of the full infinite energy
of finite-support centered ports. It uses the native camera ratio and retains
both return directions and their crossing. See [the research note](docs/MOLECULAR_TFVD_GREEN_METRIC.md).
The 27 historical paper claims and the v2.2.0 publication are unchanged.

## Concrete vertical and horizontal content

For every positive integer coordinate, the canonical cameras range over all
integer bases `b>=2`, including composite bases. The formalization represents
finite active support, the all-base partition identity, the endpoint-charge
depth-one share, the conservative Green/return mass split, residual mass in
`[1/2,1]`, the complex three-level Green stencil and its normalized-tower TFVD
chart.

The elementary atlas is a distinct seed-plus-weighted-coordinate isometry. On
one base's horizontal subspace, its own camera vanishes and the seed plus all
other cameras gives the off-base resolution identity. This horizontal theorem
is not inferred from a vertical stencil estimate.

The explicit Green estimate is

```text
C_G = 3/2 + 12 S2 + 3 S3,
S2 = sum_(b>=2) b^(-2),
S3 = sum_(b>=2) b^(-3).
```

## Exact frame and Poisson split

The paper coefficient decomposition is represented literally as

```text
external = seed + residual + G1
bulk     = G>=2
T        = ((seed, residual, G1), G>=2).
```

The Green energy identity `||Gf||^2=||G1 f||^2+||G>=2 f||^2` prevents the
global Bessel bound from being counted twice. The concrete analysis therefore
has squared-norm bounds `1/2` and `C_F=1+C_G`.

After canonical inverse-square-root normalization, the external map is bounded
below by `1/(2 C_F)`, has closed range, and supports both a restricted static
Poisson map on compatible external data and an ambient zero extension. The
coherent normalized image is the closed restricted graph.

The canonical bulk witness is `(base,n)=(2,4)` on `e4`, which lies in `G>=2`.
It yields `||B0||^2 >= 1/(4 C_F)`. The depth-one `(2,2)` witness is not evidence
for a bulk claim.

## Finite sections, Parseval and Poisson limits

The finite maps are literal common-space sections

```text
T_N = Q_N T P_N,
```

where the masks retain both `n<=N` and `base<=N`. Their ranges are finite, the
frame bounds are uniform in `N`, and `T_N f -> T f` is the exact `FS-002`
theorem.

For `FS-003`, the common-space operators

```text
Fhat_N = S_N† S_N + (1 - P_N),
V_N = S_N Fhat_N^(-1/2)
```

share the spectral lower endpoint `1/2`. Weierstrass polynomial approximation
for the real continuous functional calculus proves `V_N f -> V f` strongly.

For `FS-004`, if `A_N` and `D_N` are the external and bulk components of
`S_N`, then

```text
M_N = D_N (A_N† A_N + 1 - P_N)^(-1) A_N†.
```

The kernel proves both `M_N A_N = D_N` and strong convergence `M_N y -> M_AB
y`. The Weyl family remains a future spectral layer.

## Variable norms and sigma rigidity

For a fixed raw complex resultant `R`, every positive-definite real quadratic
metric preserves its zero:

$$
R^* A R=0 \quad\Longleftrightarrow\quad R=0.
$$

This remains true pointwise when the metric depends on `sigma` and `time`.
Changing a positive power of the score numerator also preserves the raw zero;
it does not make numerical thresholds at different powers comparable.

For the positional state

$$
\psi_{\sigma,t}(n)
=n^{-\sigma}\bigl(\cos(-t\log n)+i\sin(-t\log n)\bigr),
$$

Lean proves the sigma and time derivatives and, for every finite stencil with
real coefficients, the exact identity

$$
\partial_t R=i\,\partial_\sigma R.
$$

The corresponding real Jacobian has determinant
$\lVert\partial_\sigma R\rVert_2^2$, and the exact first-order energy is
$\lVert a\rVert_2^2(\delta^2+\tau^2)$. Thus a time shift cannot cancel a
sigma displacement inside the linearized model. Packaging
$s=\sigma+i t$ as one complex parameter and applying the pinned Mathlib
inverse function theorem also proves that a zero with nonzero complex
derivative is locally isolated.

For weighted power energy

$$
E_{q,\eta}(b,k,\sigma)
=b^{\eta k}\bigl(b^{-k\sigma}\bigr)^q,
$$

the kernel proves, for $b>1$ and $k>0$,

$$
E_{q,\eta}(b,k,\sigma)=b^{-k}
\quad\Longleftrightarrow\quad
q\sigma-\eta=1.
$$

The fixed quadratic unweighted geometry $(q,\eta)=(2,0)$ therefore selects
$\sigma=1/2$. Adaptive choices such as $q=1/\sigma$ or
$\eta=2\sigma-1$ cancel the defect by construction; they vary the measuring
law with the point. The detailed theorem map and exact nonclaims are in
[`docs/65_VARIABLE_NORM_AND_SIGMA.md`](docs/65_VARIABLE_NORM_AND_SIGMA.md).

## Reproduce the exact release evidence

```bash
lake build --wfail GreenFrame
lake env lean GreenFrame/Audit.lean
./scripts/run_audits.sh
```

The audit derives all counts from the checked tree, verifies the 17 preserved
research inputs byte-for-byte, checks the full public import closure, rejects
forbidden trust escapes and enforces the foundational allowlist
`Classical.choice`, `Quot.sound`, and `propext`.

Research Markdown and Python laboratories are provenance, not kernel premises.
The variable-norm module proves zero-set invariance for a fixed raw resultant;
it does not infer existence, location, or isolation of a zero for a named
special function. The project does not infer a special-function identity, a
functional equation, a primality result, an infinite self-adjoint height
operator, or a Weyl family.

## Citation and history

Citation metadata is in `CITATION.cff` and `.zenodo.json`. Tags `v1.0.0`,
`v2.0.0`, and `v2.1.0` remain unchanged as historical material. Release
`v2.2.0` is evidence only for the exact commit, tree and Actions runs recorded
in its audit manifest.
