import GreenFrame.Concrete.Finite.ConditionalParsevalLimit
import GreenFrame.Concrete.Analysis.AmbientPoisson

/-!
# Strong limit of the common-space finite Poisson operators

For the raw external and bulk parts `A_N` and `D_N` of the common-space
section `S_N`, the external Gram operator has a kernel on `H_N⊥`.  We remove
exactly that artificial kernel by adjoining `1 - P_N`, just as in the
Parseval finite-section argument.  The resulting ambient finite Poisson map
is

`D_N (A_N† A_N + 1 - P_N)⁻¹ A_N†`.

The uniform external lower bound supplies a common spectral gap.  Strong
convergence of the operators and their explicit adjoints, followed by the
strong continuous-functional-calculus theorem, then proves convergence to
the infinite ambient Poisson operator.
-/

noncomputable section

open scoped InnerProduct InnerProductSpace NNReal Topology
open Filter

namespace GreenFrame.Concrete

/-- External part of the embedded finite analysis section. -/
def concreteEmbeddedFiniteExternalAnalysis
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    State →L[ℂ] ConcreteExternalSpace :=
  rawExternal (concreteEmbeddedFiniteAnalysis omega N)

/-- Bulk part of the embedded finite analysis section. -/
def concreteEmbeddedFiniteBulkAnalysis
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    State →L[ℂ] BulkGreenSpace :=
  rawBulk (concreteEmbeddedFiniteAnalysis omega N)

/-- External Gram operator of a split analysis before Parseval
normalization. -/
def rawExternalGram
    {H E B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T : H →L[ℂ] HilbertSum E B) : H →L[ℂ] H :=
  (rawExternal T).adjoint.comp (rawExternal T)

/-- Common-space external Gram extension; it is the identity on the
discarded state coordinates. -/
def extendedFiniteExternalGram
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    State →L[ℂ] State :=
  rawExternalGram (concreteEmbeddedFiniteAnalysis omega N) +
    (1 - stateCoordinateCutoff N)

/-- CFC inverse of a Hilbert-space endomorphism.  Keeping the wrapper generic
lets mathlib elaborate the real self-adjoint functional calculus uniformly. -/
def operatorCFCInverse
    {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.rpow F (-1 : ℝ)

/-- CFC inverse of the extended finite external Gram operator. -/
def extendedFiniteExternalGramInverse
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    State →L[ℂ] State :=
  operatorCFCInverse (extendedFiniteExternalGram omega N)

/-- Raw infinite external Gram inverse. -/
def rawExternalGramInverse
    {H E B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T : H →L[ℂ] HilbertSum E B) : H →L[ℂ] H :=
  CFC.rpow (rawExternalGram T) (-1 : ℝ)

/-- The ambient Poisson formula written before Parseval normalization. -/
def rawAmbientPoisson
    {H E B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T : H →L[ℂ] HilbertSum E B) : E →L[ℂ] B :=
  (rawBulk T).comp
    ((rawExternalGramInverse T).comp (rawExternal T).adjoint)

/-- `ABGF-FS-004` common-space finite Poisson operator. -/
def concreteEmbeddedFinitePoisson
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    ConcreteExternalSpace →L[ℂ] BulkGreenSpace :=
  (concreteEmbeddedFiniteBulkAnalysis omega N).comp
    ((extendedFiniteExternalGramInverse omega N).comp
      (concreteEmbeddedFiniteExternalAnalysis omega N).adjoint)

private theorem concreteEmbeddedFiniteExternalAnalysis_tendsto
    (omega : AdmissibleInfinitePartition) (x : State) :
    Tendsto
      (fun N ↦ concreteEmbeddedFiniteExternalAnalysis omega N x)
      atTop
      (nhds (rawExternal (concreteAnalysisOperator omega) x)) := by
  exact (WithLp.fstL 2 ℂ ConcreteExternalSpace BulkGreenSpace).continuous.continuousAt.tendsto.comp
    (concreteEmbeddedFiniteAnalysis_tendsto omega x)

private theorem concreteEmbeddedFiniteBulkAnalysis_tendsto
    (omega : AdmissibleInfinitePartition) (x : State) :
    Tendsto
      (fun N ↦ concreteEmbeddedFiniteBulkAnalysis omega N x)
      atTop
      (nhds (rawBulk (concreteAnalysisOperator omega) x)) := by
  exact (WithLp.sndL 2 ℂ ConcreteExternalSpace BulkGreenSpace).continuous.continuousAt.tendsto.comp
    (concreteEmbeddedFiniteAnalysis_tendsto omega x)

private theorem concreteEmbeddedFiniteExternalAnalysis_adjoint_tendsto
    (omega : AdmissibleInfinitePartition) (y : ConcreteExternalSpace) :
    Tendsto
      (fun N ↦ (concreteEmbeddedFiniteExternalAnalysis omega N).adjoint y)
      atTop
      (nhds ((rawExternal (concreteAnalysisOperator omega)).adjoint y)) := by
  simp only [concreteEmbeddedFiniteExternalAnalysis, rawExternal,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  exact concreteEmbeddedFiniteAnalysis_adjoint_tendsto omega
    ((WithLp.fstL 2 ℂ ConcreteExternalSpace BulkGreenSpace).adjoint y)

private theorem concreteEmbeddedFiniteExternalAnalysis_norm_le
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    ‖concreteEmbeddedFiniteExternalAnalysis omega N‖ ≤
      ‖concreteAnalysisOperator omega‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  calc
    ‖concreteEmbeddedFiniteExternalAnalysis omega N x‖ ≤
        ‖concreteEmbeddedFiniteAnalysis omega N x‖ :=
      l2FirstProjection_norm_le _
    _ ≤ ‖concreteEmbeddedFiniteAnalysis omega N‖ * ‖x‖ :=
      (concreteEmbeddedFiniteAnalysis omega N).le_opNorm x
    _ ≤ ‖concreteAnalysisOperator omega‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_right
        (concreteEmbeddedFiniteAnalysis_norm_le omega N) (norm_nonneg x)

private theorem concreteEmbeddedFiniteBulkAnalysis_norm_le
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    ‖concreteEmbeddedFiniteBulkAnalysis omega N‖ ≤
      ‖concreteAnalysisOperator omega‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  calc
    ‖concreteEmbeddedFiniteBulkAnalysis omega N x‖ ≤
        ‖concreteEmbeddedFiniteAnalysis omega N x‖ := by
      have hsum := WithLp.prod_norm_sq_eq_of_L2
        (concreteEmbeddedFiniteAnalysis omega N x)
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [hsum]
      exact le_add_of_nonneg_left (sq_nonneg _)
    _ ≤ ‖concreteEmbeddedFiniteAnalysis omega N‖ * ‖x‖ :=
      (concreteEmbeddedFiniteAnalysis omega N).le_opNorm x
    _ ≤ ‖concreteAnalysisOperator omega‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_right
        (concreteEmbeddedFiniteAnalysis_norm_le omega N) (norm_nonneg x)

/-- The retained external rows alone keep the seed-residual lower bound. -/
private theorem concreteEmbeddedFiniteExternalAnalysis_lower
    (omega : AdmissibleInfinitePartition) {N : ℕ}
    (f : FiniteState N) :
    (1 / 2 : ℝ) * ‖(f : State)‖ ^ 2 ≤
      ‖concreteEmbeddedFiniteExternalAnalysis omega N (f : State)‖ ^ 2 := by
  have hseed :
      ‖seedResidualAnalysis omega (f : State)‖ ≤
        ‖concreteEmbeddedFiniteExternalAnalysis omega N (f : State)‖ := by
    rw [← concreteCutoff_retains_seedResidual omega f]
    exact l2FirstProjection_norm_le
      ((concreteEmbeddedFiniteAnalysis omega N (f : State)).fst)
  have hseedSq :
      ‖seedResidualAnalysis omega (f : State)‖ ^ 2 ≤
        ‖concreteEmbeddedFiniteExternalAnalysis omega N (f : State)‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hseed
  exact (seedResidualAnalysis_norm_sq_bounds omega (f : State)).1.trans hseedSq

/-- The external lower estimate applies to the cutoff of any ambient state. -/
private theorem concreteEmbeddedFiniteExternalAnalysis_lower_on_cutoff
    (omega : AdmissibleInfinitePartition) (N : ℕ) (x : State) :
    (1 / 2 : ℝ) * ‖stateCoordinateCutoff N x‖ ^ 2 ≤
      ‖concreteEmbeddedFiniteExternalAnalysis omega N x‖ ^ 2 := by
  let px : FiniteState N := ⟨stateCoordinateCutoff N x, by
    intro n hn
    simp [stateCoordinateCutoff, hn]⟩
  have hlower := concreteEmbeddedFiniteExternalAnalysis_lower omega px
  have hP := DFunLike.congr_fun (stateCoordinateCutoff_idempotent N) x
  change stateCoordinateCutoff N (stateCoordinateCutoff N x) =
    stateCoordinateCutoff N x at hP
  have hsection : concreteEmbeddedFiniteExternalAnalysis omega N
      (stateCoordinateCutoff N x) =
      concreteEmbeddedFiniteExternalAnalysis omega N x := by
    simp only [concreteEmbeddedFiniteExternalAnalysis, rawExternal_apply,
      concreteEmbeddedFiniteAnalysis_apply]
    rw [hP]
  change (1 / 2 : ℝ) * ‖stateCoordinateCutoff N x‖ ^ 2 ≤
    ‖concreteEmbeddedFiniteExternalAnalysis omega N
      (stateCoordinateCutoff N x)‖ ^ 2 at hlower
  rwa [hsection] at hlower

private theorem extendedFiniteExternalGram_re_inner
    (omega : AdmissibleInfinitePartition) (N : ℕ) (x : State) :
    RCLike.re ⟪extendedFiniteExternalGram omega N x, x⟫_ℂ =
      ‖concreteEmbeddedFiniteExternalAnalysis omega N x‖ ^ 2 +
        ‖(1 - stateCoordinateCutoff N) x‖ ^ 2 := by
  simp only [extendedFiniteExternalGram, rawExternalGram, add_apply,
    inner_add_left, map_add]
  change RCLike.re
      ⟪frameOperator (concreteEmbeddedFiniteExternalAnalysis omega N) x,
        x⟫_ℂ +
      RCLike.re ⟪(1 - stateCoordinateCutoff N) x, x⟫_ℂ = _
  rw [frameOperator_re_inner,
    stateCoordinateCutoff_complement_re_inner]

private theorem extendedFiniteExternalGram_lower_energy
    (omega : AdmissibleInfinitePartition) (N : ℕ) (x : State) :
    (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤
      RCLike.re ⟪extendedFiniteExternalGram omega N x, x⟫_ℂ := by
  rw [extendedFiniteExternalGram_re_inner]
  have hlower :=
    concreteEmbeddedFiniteExternalAnalysis_lower_on_cutoff omega N x
  have hpyth := stateCoordinateCutoff_pythagorean N x
  nlinarith [sq_nonneg ‖(1 - stateCoordinateCutoff N) x‖]

private theorem concreteRawExternalGram_re_inner
    (omega : AdmissibleInfinitePartition) (x : State) :
    RCLike.re
        ⟪rawExternalGram (concreteAnalysisOperator omega) x, x⟫_ℂ =
      ‖rawExternal (concreteAnalysisOperator omega) x‖ ^ 2 := by
  change RCLike.re
    ⟪frameOperator (rawExternal (concreteAnalysisOperator omega)) x, x⟫_ℂ = _
  rw [frameOperator_re_inner]

private theorem concreteRawExternalGram_lower_energy
    (omega : AdmissibleInfinitePartition) (x : State) :
    (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤
      RCLike.re
        ⟪rawExternalGram (concreteAnalysisOperator omega) x, x⟫_ℂ := by
  rw [concreteRawExternalGram_re_inner]
  exact (concreteSplitFrameBounds omega).external_lower_norm_sq x

private theorem extendedFiniteExternalGram_isSelfAdjoint
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    IsSelfAdjoint (extendedFiniteExternalGram omega N) :=
  (frameOperator_positive
      (concreteEmbeddedFiniteExternalAnalysis omega N)).isSelfAdjoint.add
    ((IsSelfAdjoint.one (State →L[ℂ] State)).sub
      (stateCoordinateCutoff_isSelfAdjoint N))

private theorem concreteRawExternalGram_isSelfAdjoint
    (omega : AdmissibleInfinitePartition) :
    IsSelfAdjoint (rawExternalGram (concreteAnalysisOperator omega)) :=
  (frameOperator_positive
    (rawExternal (concreteAnalysisOperator omega))).isSelfAdjoint

private theorem extendedFiniteExternalGram_nonneg
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    0 ≤ extendedFiniteExternalGram omega N := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  apply (frameOperator_positive
    (concreteEmbeddedFiniteExternalAnalysis omega N)).add
  have hId : IsIdempotentElem (1 - stateCoordinateCutoff N) :=
    stateCoordinateCutoff_complement_idempotent N
  exact ContinuousLinearMap.IsIdempotentElem.isPositive_iff_isSelfAdjoint hId |>.mpr
    ((IsSelfAdjoint.one (State →L[ℂ] State)).sub
      (stateCoordinateCutoff_isSelfAdjoint N))

private theorem concreteRawExternalGram_nonneg
    (omega : AdmissibleInfinitePartition) :
    0 ≤ rawExternalGram (concreteAnalysisOperator omega) :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).2
    (frameOperator_positive
      (rawExternal (concreteAnalysisOperator omega)))

private theorem extendedFiniteExternalGram_lower
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    algebraMap ℝ (State →L[ℂ] State) (1 / 2 : ℝ) ≤
      extendedFiniteExternalGram omega N := by
  rw [ContinuousLinearMap.le_def,
    ContinuousLinearMap.isPositive_def']
  constructor
  · apply (extendedFiniteExternalGram_isSelfAdjoint omega N).sub
    have hscalar : IsSelfAdjoint
        (algebraMap ℂ (State →L[ℂ] State)
          (algebraMap ℝ ℂ (1 / 2 : ℝ))) :=
      IsSelfAdjoint.algebraMap _
        (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all (1 / 2 : ℝ)))
    simpa only [← IsScalarTower.algebraMap_apply ℝ ℂ
      (State →L[ℂ] State)] using hscalar
  · intro x
    have hlower := extendedFiniteExternalGram_lower_energy omega N x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (State →L[ℂ] State),
      Algebra.algebraMap_eq_smul_one]
    simp only [sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, map_sub]
    simpa [inner_smul_left, inner_self_eq_norm_sq,
      ← Complex.ofReal_pow] using
      (sub_nonneg.mpr hlower)

private theorem concreteRawExternalGram_lower
    (omega : AdmissibleInfinitePartition) :
    algebraMap ℝ (State →L[ℂ] State) (1 / 2 : ℝ) ≤
      rawExternalGram (concreteAnalysisOperator omega) := by
  rw [ContinuousLinearMap.le_def,
    ContinuousLinearMap.isPositive_def']
  constructor
  · apply (concreteRawExternalGram_isSelfAdjoint omega).sub
    have hscalar : IsSelfAdjoint
        (algebraMap ℂ (State →L[ℂ] State)
          (algebraMap ℝ ℂ (1 / 2 : ℝ))) :=
      IsSelfAdjoint.algebraMap _
        (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all (1 / 2 : ℝ)))
    simpa only [← IsScalarTower.algebraMap_apply ℝ ℂ
      (State →L[ℂ] State)] using hscalar
  · intro x
    have hlower := concreteRawExternalGram_lower_energy omega x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (State →L[ℂ] State),
      Algebra.algebraMap_eq_smul_one]
    simp only [sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, map_sub]
    simpa [inner_smul_left, inner_self_eq_norm_sq,
      ← Complex.ofReal_pow] using
      (sub_nonneg.mpr hlower)

private theorem extendedFiniteExternalGram_tendsto
    (omega : AdmissibleInfinitePartition) (x : State) :
    Tendsto (fun N ↦ extendedFiniteExternalGram omega N x) atTop
      (nhds (rawExternalGram (concreteAnalysisOperator omega) x)) := by
  have hgram := strong_comp_tendsto
    (fun N ↦ (concreteEmbeddedFiniteExternalAnalysis omega N).adjoint)
    (fun N ↦ concreteEmbeddedFiniteExternalAnalysis omega N)
    (rawExternal (concreteAnalysisOperator omega)).adjoint
    (rawExternal (concreteAnalysisOperator omega))
    ‖concreteAnalysisOperator omega‖
    (fun N ↦ by
      rw [(ContinuousLinearMap.adjoint
        (E := State) (F := ConcreteExternalSpace)).norm_map]
      exact concreteEmbeddedFiniteExternalAnalysis_norm_le omega N)
    (concreteEmbeddedFiniteExternalAnalysis_adjoint_tendsto omega)
    (concreteEmbeddedFiniteExternalAnalysis_tendsto omega) x
  have hcomplement :
      Tendsto (fun N ↦ (1 - stateCoordinateCutoff N) x)
        atTop (nhds 0) := by
    simpa only [sub_apply, one_apply_eq_self, sub_self] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ x) atTop (nhds x)).sub
          (stateCoordinateCutoff_tendsto x)
  simpa only [extendedFiniteExternalGram, rawExternalGram,
    concreteEmbeddedFiniteExternalAnalysis, add_apply,
    ContinuousLinearMap.comp_apply, add_zero] using hgram.add hcomplement

private theorem extendedFiniteExternalGram_norm_le
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    ‖extendedFiniteExternalGram omega N‖ ≤
      finiteFrameSpectralUpper omega := by
  have hcomplement : ‖1 - stateCoordinateCutoff N‖ ≤ 1 + 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    change ‖x - stateCoordinateCutoff N x‖ ≤ (1 + 1) * ‖x‖
    calc
      ‖x - stateCoordinateCutoff N x‖ ≤
          ‖x‖ + ‖stateCoordinateCutoff N x‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖x‖ :=
        add_le_add le_rfl (stateCoordinateCutoff_contracts N x)
      _ = (1 + 1) * ‖x‖ := by ring
  calc
    ‖extendedFiniteExternalGram omega N‖ ≤
        ‖rawExternalGram (concreteEmbeddedFiniteAnalysis omega N)‖ +
          ‖1 - stateCoordinateCutoff N‖ := norm_add_le _ _
    _ ≤ ‖concreteEmbeddedFiniteExternalAnalysis omega N‖ *
          ‖concreteEmbeddedFiniteExternalAnalysis omega N‖ + (1 + 1) := by
      rw [rawExternalGram, ContinuousLinearMap.norm_adjoint_comp_self]
      exact add_le_add le_rfl hcomplement
    _ ≤ finiteFrameSpectralUpper omega := by
      dsimp [finiteFrameSpectralUpper]
      exact add_le_add
        (mul_self_le_mul_self (norm_nonneg _)
          (concreteEmbeddedFiniteExternalAnalysis_norm_le omega N))
        (by norm_num)

private theorem concreteRawExternalGram_norm_le
    (omega : AdmissibleInfinitePartition) :
    ‖rawExternalGram (concreteAnalysisOperator omega)‖ ≤
      finiteFrameSpectralUpper omega := by
  rw [rawExternalGram, ContinuousLinearMap.norm_adjoint_comp_self]
  have hraw : ‖rawExternal (concreteAnalysisOperator omega)‖ ≤
      ‖concreteAnalysisOperator omega‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    exact (l2FirstProjection_norm_le _).trans
      ((concreteAnalysisOperator omega).le_opNorm x)
  dsimp [finiteFrameSpectralUpper]
  nlinarith [mul_self_le_mul_self (norm_nonneg _) hraw]

private theorem rawExternalGram_inner
    {H E B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T : H →L[ℂ] HilbertSum E B) (x : H) :
    ⟪rawExternalGram T x, x⟫_ℂ =
      ⟪rawExternal T x, rawExternal T x⟫_ℂ := by
  change ⟪((rawExternal T).adjoint) (rawExternal T x), x⟫_ℂ = _
  exact (rawExternal T).adjoint_inner_left x (rawExternal T x)

private theorem rawExternalGram_isUnit
    {H E B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {T : H →L[ℂ] HilbertSum E B}
    (bounds : SplitComplexFrameBounds T) : IsUnit (rawExternalGram T) := by
  let c : ℝ≥0 := ⟨bounds.externalLower, bounds.externalLower_pos.le⟩
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map
    (rawExternalGram T) (c := c) (by exact bounds.externalLower_pos) ?_
  intro x
  change ‖x‖ ^ 2 * bounds.externalLower ≤
    ‖⟪rawExternalGram T x, x⟫_ℂ‖
  calc
    ‖x‖ ^ 2 * bounds.externalLower =
        bounds.externalLower * ‖x‖ ^ 2 := mul_comm _ _
    _ ≤ ‖rawExternal T x‖ ^ 2 :=
      bounds.external_lower_norm_sq x
    _ = ‖⟪rawExternalGram T x, x⟫_ℂ‖ := by
      rw [rawExternalGram_inner]
      exact (inner_self_eq_norm_sq (rawExternal T x)).symm.trans
        (inner_self_re_eq_norm (rawExternal T x))

private theorem rawExternalGram_strictlyPositive
    {H E B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {T : H →L[ℂ] HilbertSum E B}
    (bounds : SplitComplexFrameBounds T) :
    IsStrictlyPositive (rawExternalGram T) :=
  (rawExternalGram_isUnit bounds).isStrictlyPositive <|
    (ContinuousLinearMap.nonneg_iff_isPositive _).2
      (frameOperator_positive (rawExternal T))

private theorem inverseSqrtFrame_isUnit
    {H E B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {T : H →L[ℂ] HilbertSum E B}
    (bounds : ComplexFrameBounds T) : IsUnit (inverseSqrtFrame T) := by
  change IsUnit ((frameOperator T) ^ (-(1 / 2 : ℝ)))
  exact (CFC.isUnit_rpow_iff (frameOperator T) (-(1 / 2 : ℝ))
    (by norm_num) (frameOperator_positive T |>
      (ContinuousLinearMap.nonneg_iff_isPositive _).2)).mpr
    (frameOperator_strictlyPositive bounds).isUnit

private theorem externalGram_eq_inverseSqrt_rawExternalGram_inverseSqrt
    {H E B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (T : H →L[ℂ] HilbertSum E B) :
    externalGram T = (inverseSqrtFrame T).comp
      ((rawExternalGram T).comp (inverseSqrtFrame T)) := by
  simp only [externalGram, normalizedExternal, rawExternalGram,
    ContinuousLinearMap.adjoint_comp, inverseSqrtFrame_adjoint,
    ContinuousLinearMap.comp_assoc]

private theorem externalGramInverse_eq_raw
    {H E B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {T : H →L[ℂ] HilbertSum E B}
    (bounds : SplitComplexFrameBounds T) :
    externalGramInverse T =
      (Ring.inverse (inverseSqrtFrame T)).comp
        ((rawExternalGramInverse T).comp
          (Ring.inverse (inverseSqrtFrame T))) := by
  rw [externalGramInverse]
  change (externalGram T) ^ (-1 : ℝ) = _
  rw [← CFC.inverse_eq_rpow_neg_one
      (externalGram_strictlyPositive bounds),
    externalGram_eq_inverseSqrt_rawExternalGram_inverseSqrt]
  change Ring.inverse
      (inverseSqrtFrame T * (rawExternalGram T * inverseSqrtFrame T)) =
    Ring.inverse (inverseSqrtFrame T) *
      (rawExternalGramInverse T * Ring.inverse (inverseSqrtFrame T))
  rw [Ring.inverse_mul (Or.inl (inverseSqrtFrame_isUnit
      bounds.toComplexFrameBounds)),
    Ring.inverse_mul (Or.inr (inverseSqrtFrame_isUnit
      bounds.toComplexFrameBounds))]
  rw [rawExternalGramInverse]
  change Ring.inverse (inverseSqrtFrame T) *
      Ring.inverse (rawExternalGram T) *
      Ring.inverse (inverseSqrtFrame T) =
    Ring.inverse (inverseSqrtFrame T) *
      ((rawExternalGram T) ^ (-1 : ℝ) *
        Ring.inverse (inverseSqrtFrame T))
  rw [← CFC.inverse_eq_rpow_neg_one
    (rawExternalGram_strictlyPositive bounds)]
  ac_rfl

/-- Canonical Parseval normalization does not change the ambient Poisson
operator: the two inverse square-root factors cancel from the weighted
external pseudoinverse. -/
private theorem ambientPoisson_eq_rawAmbientPoisson
    {H E B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    {T : H →L[ℂ] HilbertSum E B}
    (bounds : SplitComplexFrameBounds T) :
    ambientPoisson T = rawAmbientPoisson T := by
  have hRunit := inverseSqrtFrame_isUnit bounds.toComplexFrameBounds
  have hRright : (inverseSqrtFrame T).comp
      (Ring.inverse (inverseSqrtFrame T)) = 1 :=
    Ring.mul_inverse_cancel _ hRunit
  have hRleft : (Ring.inverse (inverseSqrtFrame T)).comp
      (inverseSqrtFrame T) = 1 :=
    Ring.inverse_mul_cancel _ hRunit
  simp only [ambientPoisson, ambientExternalSynthesis, normalizedBulk,
    normalizedExternal, rawAmbientPoisson,
    ContinuousLinearMap.adjoint_comp, inverseSqrtFrame_adjoint,
    externalGramInverse_eq_raw bounds,
    ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc
      (inverseSqrtFrame T) (Ring.inverse (inverseSqrtFrame T)),
    hRright, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  rw [← ContinuousLinearMap.comp_assoc
      (Ring.inverse (inverseSqrtFrame T)) (inverseSqrtFrame T),
    hRleft, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

private theorem extendedFiniteExternalGram_isUnit
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    IsUnit (extendedFiniteExternalGram omega N) := by
  let c : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map
    (extendedFiniteExternalGram omega N) (c := c) (by
      change 0 < (1 / 2 : ℝ)
      norm_num) ?_
  intro x
  change ‖x‖ ^ 2 * (1 / 2 : ℝ) ≤
    ‖⟪extendedFiniteExternalGram omega N x, x⟫_ℂ‖
  calc
    ‖x‖ ^ 2 * (1 / 2 : ℝ) = (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
      mul_comm _ _
    _ ≤ RCLike.re ⟪extendedFiniteExternalGram omega N x, x⟫_ℂ :=
      extendedFiniteExternalGram_lower_energy omega N x
    _ ≤ ‖⟪extendedFiniteExternalGram omega N x, x⟫_ℂ‖ :=
      Complex.re_le_norm _

private theorem extendedFiniteExternalGram_strictlyPositive
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    IsStrictlyPositive (extendedFiniteExternalGram omega N) :=
  (extendedFiniteExternalGram_isUnit omega N).isStrictlyPositive
    (extendedFiniteExternalGram_nonneg omega N)

/-- A coercive positive operator with lower endpoint `1/2` has inverse norm
at most `2`. -/
private theorem operatorCFCInverse_comp_self
    {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : H →L[ℂ] H) (hG : IsStrictlyPositive G) :
    (operatorCFCInverse G).comp G = 1 := by
  simpa only [operatorCFCInverse, CFC.rpow_eq_pow,
    ContinuousLinearMap.mul_def, CFC.rpow_one G hG.nonneg] using
    CFC.rpow_neg_mul_rpow (a := G) 1 hG

private theorem operatorCFCInverse_norm_le_two
    {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (G : H →L[ℂ] H) (hG : IsStrictlyPositive G)
    (hlower : ∀ x, (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤
      RCLike.re ⟪G x, x⟫_ℂ) :
    ‖operatorCFCInverse G‖ ≤ 2 := by
  have hcancel : G.comp (operatorCFCInverse G) = 1 := by
    simpa only [operatorCFCInverse, CFC.rpow_eq_pow,
      ContinuousLinearMap.mul_def, CFC.rpow_one G hG.nonneg] using
      CFC.rpow_mul_rpow_neg (a := G) 1 hG
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro y
  let z := operatorCFCInverse G y
  have hGz : G z = y := by
    have h := DFunLike.congr_fun hcancel y
    simpa only [ContinuousLinearMap.comp_apply,
      one_apply_eq_self] using h
  have hupper : RCLike.re ⟪G z, z⟫_ℂ ≤ ‖y‖ * ‖z‖ := by
    rw [hGz]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  by_cases hz : z = 0
  · simp [z, hz]
  · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hlo := hlower z
    change ‖z‖ ≤ 2 * ‖y‖
    nlinarith [norm_nonneg y]

private theorem extendedFiniteExternalGramInverse_norm_le
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    ‖extendedFiniteExternalGramInverse omega N‖ ≤ 2 :=
  operatorCFCInverse_norm_le_two
    (extendedFiniteExternalGram omega N)
    (extendedFiniteExternalGram_strictlyPositive omega N)
    (extendedFiniteExternalGram_lower_energy omega N)

private theorem concreteEmbeddedFiniteExternalAnalysis_comp_cutoff
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    (concreteEmbeddedFiniteExternalAnalysis omega N).comp
      (stateCoordinateCutoff N) =
        concreteEmbeddedFiniteExternalAnalysis omega N := by
  apply ContinuousLinearMap.ext
  intro x
  have hP := DFunLike.congr_fun (stateCoordinateCutoff_idempotent N) x
  change stateCoordinateCutoff N (stateCoordinateCutoff N x) =
    stateCoordinateCutoff N x at hP
  simp only [concreteEmbeddedFiniteExternalAnalysis, rawExternal_apply,
    concreteEmbeddedFiniteAnalysis_apply, ContinuousLinearMap.comp_apply]
  rw [hP]

private theorem concreteEmbeddedFiniteBulkAnalysis_comp_cutoff
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    (concreteEmbeddedFiniteBulkAnalysis omega N).comp
      (stateCoordinateCutoff N) =
        concreteEmbeddedFiniteBulkAnalysis omega N := by
  apply ContinuousLinearMap.ext
  intro x
  have hP := DFunLike.congr_fun (stateCoordinateCutoff_idempotent N) x
  change stateCoordinateCutoff N (stateCoordinateCutoff N x) =
    stateCoordinateCutoff N x at hP
  simp only [concreteEmbeddedFiniteBulkAnalysis, rawBulk_apply,
    concreteEmbeddedFiniteAnalysis_apply, ContinuousLinearMap.comp_apply]
  rw [hP]

private theorem extendedFiniteExternalGram_comp_cutoff
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    (extendedFiniteExternalGram omega N).comp
      (stateCoordinateCutoff N) =
        rawExternalGram (concreteEmbeddedFiniteAnalysis omega N) := by
  apply ContinuousLinearMap.ext
  intro x
  have hP := DFunLike.congr_fun (stateCoordinateCutoff_idempotent N) x
  change stateCoordinateCutoff N (stateCoordinateCutoff N x) =
    stateCoordinateCutoff N x at hP
  have hA := DFunLike.congr_fun
    (concreteEmbeddedFiniteExternalAnalysis_comp_cutoff omega N) x
  change concreteEmbeddedFiniteExternalAnalysis omega N
      (stateCoordinateCutoff N x) =
    concreteEmbeddedFiniteExternalAnalysis omega N x at hA
  change
    (concreteEmbeddedFiniteExternalAnalysis omega N).adjoint
        (concreteEmbeddedFiniteExternalAnalysis omega N
          (stateCoordinateCutoff N x)) +
      (stateCoordinateCutoff N x -
        stateCoordinateCutoff N (stateCoordinateCutoff N x)) =
    (concreteEmbeddedFiniteExternalAnalysis omega N).adjoint
      (concreteEmbeddedFiniteExternalAnalysis omega N x)
  rw [hA, hP, sub_self, add_zero]

private theorem extendedFiniteExternalGramInverse_comp_gram
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    (extendedFiniteExternalGramInverse omega N).comp
      (extendedFiniteExternalGram omega N) = 1 := by
  exact operatorCFCInverse_comp_self
    (extendedFiniteExternalGram omega N)
    (extendedFiniteExternalGram_strictlyPositive omega N)

private theorem extendedFiniteExternalGramInverse_comp_rawGram
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    (extendedFiniteExternalGramInverse omega N).comp
      (rawExternalGram (concreteEmbeddedFiniteAnalysis omega N)) =
        stateCoordinateCutoff N := by
  calc
    (extendedFiniteExternalGramInverse omega N).comp
        (rawExternalGram (concreteEmbeddedFiniteAnalysis omega N)) =
      (extendedFiniteExternalGramInverse omega N).comp
        ((extendedFiniteExternalGram omega N).comp
          (stateCoordinateCutoff N)) := by
            rw [extendedFiniteExternalGram_comp_cutoff]
    _ = ((extendedFiniteExternalGramInverse omega N).comp
          (extendedFiniteExternalGram omega N)).comp
            (stateCoordinateCutoff N) := by
          rw [ContinuousLinearMap.comp_assoc]
    _ = stateCoordinateCutoff N := by
      rw [extendedFiniteExternalGramInverse_comp_gram,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

/-- Every finite Poisson map satisfies the exact coherent intertwining
identity on the common ambient spaces. -/
theorem concreteEmbeddedFinitePoisson_intertwining
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    (concreteEmbeddedFinitePoisson omega N).comp
        (concreteEmbeddedFiniteExternalAnalysis omega N) =
      concreteEmbeddedFiniteBulkAnalysis omega N := by
  calc
    (concreteEmbeddedFinitePoisson omega N).comp
        (concreteEmbeddedFiniteExternalAnalysis omega N) =
      (concreteEmbeddedFiniteBulkAnalysis omega N).comp
        ((extendedFiniteExternalGramInverse omega N).comp
      (rawExternalGram
            (concreteEmbeddedFiniteAnalysis omega N))) := by
        simp only [concreteEmbeddedFinitePoisson,
          concreteEmbeddedFiniteExternalAnalysis, rawExternalGram,
          ContinuousLinearMap.comp_assoc]
    _ = (concreteEmbeddedFiniteBulkAnalysis omega N).comp
          (stateCoordinateCutoff N) := by
      rw [extendedFiniteExternalGramInverse_comp_rawGram]
    _ = concreteEmbeddedFiniteBulkAnalysis omega N :=
      concreteEmbeddedFiniteBulkAnalysis_comp_cutoff omega N

/-- The extended external Gram inverses converge strongly to the inverse of
the infinite raw external Gram. -/
private theorem extendedFiniteExternalGramInverse_tendsto
    (omega : AdmissibleInfinitePartition) (x : State) :
    Tendsto (fun N ↦ extendedFiniteExternalGramInverse omega N x) atTop
      (nhds (rawExternalGramInverse
        (concreteAnalysisOperator omega) x)) := by
  letI : ContinuousFunctionalCalculus ℝ
      (State →L[ℂ] State) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let f : ℝ → ℝ := fun t ↦ t ^ (-1 : ℝ)
  have hf : ContinuousOn f
      (Set.Icc (1 / 2 : ℝ) (finiteFrameSpectralUpper omega)) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t (-1 : ℝ)
      (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hcfc := cfc_strong_tendsto_of_common_bounds
    (fun N ↦ extendedFiniteExternalGram omega N)
    (rawExternalGram (concreteAnalysisOperator omega))
    (1 / 2 : ℝ) (finiteFrameSpectralUpper omega)
    (extendedFiniteExternalGram_isSelfAdjoint omega)
    (concreteRawExternalGram_isSelfAdjoint omega)
    (extendedFiniteExternalGram_lower omega)
    (concreteRawExternalGram_lower omega)
    (extendedFiniteExternalGram_norm_le omega)
    (concreteRawExternalGram_norm_le omega)
    (extendedFiniteExternalGram_tendsto omega) f hf x
  change Tendsto
    (fun N ↦ CFC.rpow (extendedFiniteExternalGram omega N)
      (-1 : ℝ) x) atTop
    (nhds (CFC.rpow
      (rawExternalGram (concreteAnalysisOperator omega)) (-1 : ℝ) x))
  convert hcfc using 1
  · funext N
    change ((extendedFiniteExternalGram omega N) ^
      (-1 : ℝ)) x = (cfc f
        (extendedFiniteExternalGram omega N)) x
    rw [CFC.rpow_eq_cfc_real
      (extendedFiniteExternalGram_nonneg omega N)]
  · apply congrArg nhds
    change ((rawExternalGram (concreteAnalysisOperator omega)) ^
      (-1 : ℝ)) x = (cfc f
        (rawExternalGram (concreteAnalysisOperator omega))) x
    rw [CFC.rpow_eq_cfc_real
      (concreteRawExternalGram_nonneg omega)]

/-- `ABGF-FS-004`, raw formula: the common-space finite Poisson operators
converge strongly to the infinite raw external-Gram formula. -/
private theorem concreteEmbeddedFinitePoisson_tendsto_raw
    (omega : AdmissibleInfinitePartition) (y : ConcreteExternalSpace) :
    Tendsto (fun N ↦ concreteEmbeddedFinitePoisson omega N y) atTop
      (nhds (rawAmbientPoisson (concreteAnalysisOperator omega) y)) := by
  have hpoisson := strong_comp_tendsto
    (fun N ↦ concreteEmbeddedFiniteBulkAnalysis omega N)
    (fun N ↦ (extendedFiniteExternalGramInverse omega N).comp
      (concreteEmbeddedFiniteExternalAnalysis omega N).adjoint)
    (rawBulk (concreteAnalysisOperator omega))
    ((rawExternalGramInverse (concreteAnalysisOperator omega)).comp
      (rawExternal (concreteAnalysisOperator omega)).adjoint)
    ‖concreteAnalysisOperator omega‖
    (concreteEmbeddedFiniteBulkAnalysis_norm_le omega)
    (concreteEmbeddedFiniteBulkAnalysis_tendsto omega)
    (fun z ↦ strong_comp_tendsto
      (fun N ↦ extendedFiniteExternalGramInverse omega N)
      (fun N ↦ (concreteEmbeddedFiniteExternalAnalysis omega N).adjoint)
      (rawExternalGramInverse (concreteAnalysisOperator omega))
      (rawExternal (concreteAnalysisOperator omega)).adjoint
      2
      (extendedFiniteExternalGramInverse_norm_le omega)
      (extendedFiniteExternalGramInverse_tendsto omega)
      (concreteEmbeddedFiniteExternalAnalysis_adjoint_tendsto omega) z)
    y
  simpa only [concreteEmbeddedFinitePoisson, rawAmbientPoisson,
    ContinuousLinearMap.comp_apply] using hpoisson

/-- `ABGF-FS-004`: the common-space finite Poisson operators converge
strongly to the repository's canonical ambient Poisson operator. -/
theorem concreteEmbeddedFinitePoisson_tendsto
    (omega : AdmissibleInfinitePartition) (y : ConcreteExternalSpace) :
    Tendsto (fun N ↦ concreteEmbeddedFinitePoisson omega N y) atTop
      (nhds (ambientPoisson (concreteAnalysisOperator omega) y)) := by
  rw [ambientPoisson_eq_rawAmbientPoisson
    (concreteSplitFrameBounds omega)]
  exact concreteEmbeddedFinitePoisson_tendsto_raw omega y

end GreenFrame.Concrete
