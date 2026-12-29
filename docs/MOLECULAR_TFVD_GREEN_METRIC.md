# Molecular TFVD: exact Green Gram and streaming energy

This is a post-v2.2 research extension, not a change to the 27 paper claims
or to the historical v2.2.0 release tag. The new public module is
GreenFrame.Concrete.Analysis.MolecularTFVDGreenMetric.

## Coordinate convention

On a fixed camera write eta = carryRatio(code), q = eta^2 = 1/b. A
molecular center has c_n = c_0 b^n and observer X_n = r/c_n = X_0 q^n.
The centered vertical port at j is normalized by eta^{-1} at its forward
neighbor. The causal normalized tower stencil at depth at least two is
eta times the centered port at the parent. At depth one the original
guard remains unchanged. The Green column is

    K_j(n) = (n-j) eta^(n-j) if j<n, else zero.

Compared with the formal kernel (l+1) eta^l, the centered synthesis has
one delay and one factor eta. The theorem greenColumn_causal_impulse
checks this actual column against the causal second difference. The
column of index zero is the slope return, not an interior event.

## Exact closed Gram and readout

Put A = q/(1-q)^2 and C = q(1+q)/(1-q)^3.
For d = |j-k|, the infinite Gram entry is eta^d (C + d A).
Both the common-tail series and the complete, zero-padded column pairing
are HasSum theorems. For the return value eta^n and slope n eta^n the
crossings are respectively eta^j A and eta^j (C + j A).
The return-value column has energy 1/(1-q).

The geometric observer pairing is K_j^*g = g_0 q^j lambda/(1-lambda)^2,
lambda = eta q = eta^3. Keeping the boundary coefficient h and the
slope at B(0), the complete readout uses this formula plus the return
term h g_0/(1-lambda); no state vector is synthesized.

## Explicit streaming recurrence

For the coefficient B(j), keep P,D and E, initially zero:

    E_next = E + C B(j)^2 + 2 B(j) (C P + A D)
    P_next = eta (P + B(j))
    D_next = eta (D + P + B(j))

The old P is used in D_next. The Lean energyScan function and energyScan_eq
prove that this one-pass state agrees exactly with the dense Gram.
The auxiliary observerScan carries current geometric weight and accumulated
readout; it handles the value-port crossing without discarding it.
fullEnergyScan_hasSum certifies the energy of the infinite synthesis
from finite-support ports. complexFullEnergyScan_hasSum proves the same
for the two real quadratures of a complex port. These recurrences require
O(N) algebraic operations and O(1) auxiliary state; no runtime claim about
Lean's noncomputable real implementation is made.

## Projective transport

For X=r/c, Y=X/(1-X), v=(1-X)u, both Yv=Xu and
|u|^2=(1-X)^(-2)|v|^2 hold (also for complex u). The latter is a weighted
metric, not an ordinary Euclidean isometry. The pointwise projective
Green weight is distinct from the vertical convolution operator.

## Scope and reproduction

The existing atlas/Poisson theorem, claim statuses, depth-one convention,
immutable paper inputs, toolchain and historical release metadata are
unchanged. The ordered theorem and axiom inventories are extended only.
The centered fiber formulas apply to every coded camera separately and
finite-support port sequences prolonged by zero. They compute the full
infinite synthesized tail, not just a finite material prefix. They do not
assert that arbitrary material states can be recovered from horizontal
brackets, that infinite multicamera molecular energy is summable, or that
the Green Gram equals a moment Hankel Gram.

The accompanying standalone Python/mpmath laboratory compares the analytic
vertical Mellin-mode tail formulas with independently evaluated complete
molecules, projective metric, direct TFVD reconstruction, and the streaming
Green energy. It tests 20 Mellin-fiber cases and four generic port cases.
The Mellin Taylor expansion and numerical error estimates are experimental
checks in this extension, not Lean-certified all-order bounds.

Run from the repository root:

    python3 research/molecular_tfvd/carry_molecular_tfvd_green_lab.py --output /tmp/carry_molecular_tfvd_green_results.json

Run the full repository kernel and trust audit with:

    bash scripts/run_audits.sh
