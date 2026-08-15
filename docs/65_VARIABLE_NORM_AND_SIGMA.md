# Variable norm and the positional sigma direction

This document records the kernel-checked part of the variable-norm
investigation. The formal statements are in
[`GreenFrame/Analysis/VariableNormSigma.lean`](../GreenFrame/Analysis/VariableNormSigma.lean),
and the preserved research note is
[`research/inputs/INVESTIGACAO_NORMA_VARIAVEL_E_SIGMA.md`](../research/inputs/INVESTIGACAO_NORMA_VARIAVEL_E_SIGMA.md).

The formalization keeps three operations separate:

1. measuring one fixed resultant with another positive quadratic metric;
2. changing the exponent law that converts amplitude into energy;
3. changing the readout itself.

They are not interchangeable.

## Causal boundary: carry mass comes first

This module does not choose the law $b^{-k}$ in order to obtain
$\sigma=1/2$. The mass

$$
\mu_b(k)=b^{-k}
$$

is the scalar input supplied by positional carry counting: a depth-$k$ event
occupies one of the $b^k$ equiprobable residual classes. The variable-norm
layer begins only after this law is fixed and asks which amplitude-to-energy
rules reproduce it.

The residue-class derivation is formalized in the separate foundational
[`carry-geometry`](https://github.com/thiagomassensini/carry-geometry/tree/v0.1.0)
repository. In this Green-frame module, $b^{-k}$ is the explicit interface to
that earlier layer; it is not re-postulated as a conclusion about `sigma`.

Consequently, the implication

$$
(q,\eta)=(2,0)
\quad\Longrightarrow\quad
\sigma=\frac12
$$

is a classification theorem, not a normalization choice. The module imports
only generic Mathlib arithmetic and analysis infrastructure; no prime
predicate, named special function, special-function zero, or functional
equation occurs in its declarations or proofs.

Lean packages a real coordinate pair as a complex number where this makes the
calculus API shorter. This adds no degree of freedom: `complexCoordinateVector`
and `unpackComplex` recover the two real coordinates literally, and
multiplication by $i$ is proved to be exactly the real quarter-turn
$J(x,y)=(-y,x)$. The finite stencil coefficients remain real throughout.

## A positive quadratic metric does not move a raw zero

For a complex resultant `z`, Lean uses its real coordinate vector

$$
v(z)=(\mathop{\rm Re} z,\mathop{\rm Im} z)
$$

and defines

$$
Q_A(z)=v(z)^* A v(z).
$$

If `A` is positive definite, `GF-512` proves

$$
Q_A(z)=0 \quad\Longleftrightarrow\quad z=0.
$$

`GF-513` applies this pointwise to an arbitrary family
$A=A(\sigma,t)$. Thus a parameter-dependent positive-definite measuring
metric can change scale and conditioning, but it cannot create or remove a
zero of the fixed raw resultant.

For every real power $q>0$, `GF-514` also proves

$$
\lVert z\rVert^q=0 \quad\Longleftrightarrow\quad z=0.
$$

This theorem concerns the numerator of a power score. It does not identify
scores with different powers, denominators, or numerical thresholds.

## Exact positional wave and derivatives

For a positive integer coordinate $n$, the variable-sigma state is defined by

$$
\psi_{\sigma,t}(n)
=\exp\bigl(-\sigma\log n-i t\log n\bigr).
$$

`GF-515` proves the exact trigonometric presentation

$$
\psi_{\sigma,t}(n)
=n^{-\sigma}
\bigl(\cos(-t\log n)+i\sin(-t\log n)\bigr).
$$

`GF-516` and `GF-517` are actual `HasDerivAt` statements for the sigma and
time variables. Their closed derivatives satisfy, by `GF-518`,

$$
\partial_t\psi=i\,\partial_\sigma\psi.
$$

The finite operator model is not an unspecified black box. A
`FinitePositionalStencil` consists of a finite set of positive integer
coordinates and one real coefficient for each coordinate. Its resultant is

$$
R(\sigma,t)=\sum_n c_n\psi_{\sigma,t}(n),
\qquad c_n\in\mathbb R.
$$

Finite sums preserve both derivatives (`GF-519`, `GF-520`) and the exact
quarter-turn identity (`GF-521`):

$$
\partial_tR=i\,\partial_\sigma R.
$$

The restriction to real coefficients is the precise hypothesis under which
the stencil commutes with the real-plane quarter-turn.

The same state can be packaged as the entire function

$$
\psi_n(s)=\exp(-s\log n),
\qquad s=\sigma+i t.
$$

`GF-538` proves its strict complex derivative, and `GF-539` proves that
substitution of $s=\sigma+i t$ recovers the two-real-parameter state exactly.
For the finite stencil, `GF-540` proves the strict derivative of its entire
resultant, while `GF-541` and `GF-542` identify its value and derivative with
the real-parameter resultant and sigma derivative.

This permits use of the inverse function theorem already present in the pinned
Mathlib. If the complex derivative is nonzero, `GF-543` gives a neighborhood
on which the resultant is injective. If the parameter is also a zero,
`GF-544` proves that it is the unique zero in some neighborhood. Thus the
simple-zero isolation statement from the investigation is kernel checked for
the finite real positional stencil. `GF-545` packages the conclusion directly
from the real hypotheses $R(\sigma,t)=0$ and
$\partial_\sigma R(\sigma,t)\neq0$.

## Jacobian and first-order transverse energy

After identifying a complex number with a real pair, multiplication by $i$ is
the quarter-turn

$$
J(x,y)=(-y,x).
$$

This identification is `GF-522`. For any real-plane vector $a$, `GF-523`
proves

$$
\det[a,Ja]=\lVert a\rVert_2^2.
$$

Consequently, the derivative columns of a finite positional stencil satisfy
(`GF-524`)

$$
\det\bigl[\partial_\sigma R,\partial_tR\bigr]
=\lVert\partial_\sigma R\rVert_2^2.
$$

If the sigma derivative is nonzero, `GF-525` and `GF-526` make this determinant
strictly positive. The exact linearized model is (`GF-527`)

$$
\lVert \delta a+\tau Ja\rVert_2^2
=\lVert a\rVert_2^2(\delta^2+\tau^2).
$$

Hence `GF-528` proves that, inside this first-order model, a time displacement
cannot reduce the energy below the pure sigma displacement:

$$
\lVert a\rVert_2^2\delta^2
\leq
\lVert \delta a+\tau Ja\rVert_2^2.
$$

These are kernel theorems about the differential and its exact linear model;
the neighborhood isolation theorem is supplied separately by `GF-544`.

## Changing the amplitude-to-energy law

For real base, depth, power, depth tilt, and radial exponent, define

$$
E_{q,\eta}(b,k,\sigma)
=b^{\eta k}\bigl(b^{-k\sigma}\bigr)^q.
$$

For $b>0$, `GF-529` proves the closed exponent form

$$
E_{q,\eta}(b,k,\sigma)
=b^{-k(q\sigma-\eta)}.
$$

The carry-mass model is

$$
\mu(b,k)=b^{-k}.
$$

For a nondegenerate positional base $b>1$ and positive depth $k>0$, `GF-530`
proves the exact equivalence

$$
E_{q,\eta}(b,k,\sigma)=\mu(b,k)
\quad\Longleftrightarrow\quad
q\sigma-\eta=1.
$$

With

$$
\Theta(q,\eta,\sigma)=q\sigma-\eta-1,
$$

`GF-531` identifies compatibility with $\Theta=0$. Its specializations are:

- `GF-532`: quadratic unweighted compatibility is equivalent to
  $\sigma=1/2$;
- `GF-533`: with neutral weights and $q\neq0$, compatibility is equivalent to
  $\sigma=1/q$;
- `GF-534`: at quadratic power, compatibility is equivalent to
  $\sigma=(1+\eta)/2$;
- `GF-535`: selecting $q=1/\sigma$ pointwise cancels the defect by
  construction when $\sigma\neq0$;
- `GF-536`: selecting $\eta=2\sigma-1$ pointwise cancels the quadratic defect
  by construction.

The last two facts do not weaken canonical rigidity. They certify that a
parameter-dependent measuring law can be chosen to cancel exactly the defect
that the fixed law was intended to detect.

## Changing the readout

The finite power-dual readout is defined as

$$
R_q=\sum_n \lVert z_n\rVert^{q-2}z_n.
$$

`GF-537` proves only the canonical identification

$$
R_2=\sum_n z_n.
$$

No theorem in this release promotes the exploratory $q\neq2$ continuation,
its numerical table, or an infinite-cutoff limit. Those computations remain
research evidence rather than kernel premises.

## Exact release boundary

The kernel-checked conclusions are therefore:

- positive-definite measurement families preserve the zero set of a fixed raw
  resultant;
- finite real positional stencils satisfy the exact sigma/time quarter-turn
  derivative identity;
- their derivative Jacobian has determinant equal to transverse quadratic
  energy;
- a zero of the finite complex-parameter resultant with nonzero derivative is
  locally isolated;
- mass compatibility is exactly the affine surface $q\sigma-\eta=1$;
- the canonical fixed Hilbert choice $(q,\eta)=(2,0)$ selects
  $\sigma=1/2$;
- the power-dual readout coincides with the original linear readout at $q=2$.

The numerical C2 values, local root continuation, explicit Taylor remainder
estimates, and $q\neq2$ infinite-limit behavior are not kernel-checked claims
of this module.
