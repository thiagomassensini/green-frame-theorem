import GreenFrame.Concrete.Finite.ConcreteStrongAnalysisLimit
import GreenFrame.Concrete.Finite.StrongFunctionalCalculus
import GreenFrame.Concrete.Analysis.CanonicalParseval
import GreenFrame.Concrete.Analysis.OperatorInverseSqrt
/-!
# Strong limit of the normalized finite analyses

All finite operators live on the common ambient `State` space.  Uniform
coercivity and a polynomial-approximation argument for the continuous
functional calculus prove strong convergence of the inverse square roots of
the extended finite frame operators.

The normalized `ABGF-FS-003` conclusion then follows from the concrete
`ABGF-FS-002` limit and the uniform operator bound supplied directly by the
contractive state/coefficient masks.  The former conditional implication is
retained as a compatibility theorem, but its hypothesis is now discharged.
-/

noncomputable section

open scoped ENNReal InnerProduct InnerProductSpace lp Topology
open Filter

namespace GreenFrame.Concrete

/-- Common-space finite frame operator, made nondegenerate on the complement
of `H_N` by the identity-minus-state-cutoff term. -/
noncomputable def extendedFiniteFrameOperator
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    State →L[ℂ] State :=
  frameOperator (concreteEmbeddedFiniteAnalysis omega N) +
    (1 - stateCoordinateCutoff N)

/-- Continuous-functional-calculus inverse square root of the common-space
finite frame operator. -/
noncomputable def extendedFiniteInverseSqrt
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    State →L[ℂ] State :=
  operatorInverseSqrt (extendedFiniteFrameOperator omega N)

/-- Embedded normalized finite analysis `S_N R_N` in the fixed coefficient
space. -/
noncomputable def concreteEmbeddedCanonicalAnalysis
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    State →L[ℂ] ConcreteAnalysisSpace :=
  (concreteEmbeddedFiniteAnalysis omega N).comp
    (extendedFiniteInverseSqrt omega N)

/-- The embedded sections inherit the norm of the infinite analysis because
both coordinate masks are contractions. -/
theorem concreteEmbeddedFiniteAnalysis_norm_le
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    ‖concreteEmbeddedFiniteAnalysis omega N‖ ≤
      ‖concreteAnalysisOperator omega‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  rw [concreteEmbeddedFiniteAnalysis_apply]
  calc
    ‖concreteCoefficientCutoff N
        (concreteAnalysisOperator omega (stateCoordinateCutoff N x))‖ ≤
        ‖concreteAnalysisOperator omega (stateCoordinateCutoff N x)‖ :=
      concreteCoefficientCutoff_contracts N _
    _ ≤ ‖concreteAnalysisOperator omega‖ *
        ‖stateCoordinateCutoff N x‖ :=
      (concreteAnalysisOperator omega).le_opNorm _
    _ ≤ ‖concreteAnalysisOperator omega‖ * ‖x‖ :=
      mul_le_mul_of_nonneg_left
        (stateCoordinateCutoff_contracts N x) (norm_nonneg _)

/-- Explicit adjoint of `Q_N T P_N`; orthogonality of the coordinate masks
is essential here. -/
private theorem concreteEmbeddedFiniteAnalysis_adjoint
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    (concreteEmbeddedFiniteAnalysis omega N).adjoint =
      (stateCoordinateCutoff N).comp
        ((concreteAnalysisOperator omega).adjoint.comp
          (concreteCoefficientCutoff N)) := by
  simp only [concreteEmbeddedFiniteAnalysis, embeddedAnalysisSection,
    ContinuousLinearMap.adjoint_comp, stateCoordinateCutoff_adjoint,
    concreteCoefficientCutoff_adjoint]
  exact ContinuousLinearMap.comp_assoc _ _ _

/-- The concrete adjoints converge strongly as well.  This does not follow
from abstract strong convergence alone; it follows from the explicit
self-adjoint masks in the formula above. -/
theorem concreteEmbeddedFiniteAnalysis_adjoint_tendsto
    (omega : AdmissibleInfinitePartition) (y : ConcreteAnalysisSpace) :
    Tendsto (fun N ↦ (concreteEmbeddedFiniteAnalysis omega N).adjoint y)
      atTop (nhds ((concreteAnalysisOperator omega).adjoint y)) := by
  simp only [concreteEmbeddedFiniteAnalysis_adjoint,
    ContinuousLinearMap.comp_apply]
  have hright (z : ConcreteAnalysisSpace) :
      Tendsto
        (fun N ↦ (concreteAnalysisOperator omega).adjoint
          (concreteCoefficientCutoff N z)) atTop
        (nhds ((concreteAnalysisOperator omega).adjoint z)) :=
    (concreteAnalysisOperator omega).adjoint.continuous.continuousAt.tendsto.comp
      (concreteCoefficientCutoff_tendsto z)
  exact strong_comp_tendsto stateCoordinateCutoff
    (fun N ↦ (concreteAnalysisOperator omega).adjoint.comp
      (concreteCoefficientCutoff N))
    (1 : State →L[ℂ] State) (concreteAnalysisOperator omega).adjoint
    1
    (fun N ↦ by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro x
      simpa using stateCoordinateCutoff_contracts N x)
    stateCoordinateCutoff_tendsto hright y

/-- The extended finite frame operators converge strongly to the infinite
frame operator. -/
private theorem extendedFiniteFrameOperator_tendsto
    (omega : AdmissibleInfinitePartition) (x : State) :
    Tendsto (fun N ↦ extendedFiniteFrameOperator omega N x) atTop
      (nhds (frameOperator (concreteAnalysisOperator omega) x)) := by
  have hframe := strong_comp_tendsto
    (fun N ↦ (concreteEmbeddedFiniteAnalysis omega N).adjoint)
    (fun N ↦ concreteEmbeddedFiniteAnalysis omega N)
    (concreteAnalysisOperator omega).adjoint
    (concreteAnalysisOperator omega)
    ‖concreteAnalysisOperator omega‖
    (fun N ↦ by
      simpa using concreteEmbeddedFiniteAnalysis_norm_le omega N)
    (concreteEmbeddedFiniteAnalysis_adjoint_tendsto omega)
    (concreteEmbeddedFiniteAnalysis_tendsto omega) x
  have hcomplement :
      Tendsto (fun N ↦ (1 - stateCoordinateCutoff N) x) atTop (nhds 0) := by
    simpa only [sub_apply, one_apply_eq_self, sub_self] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ x) atTop (nhds x)).sub
          (stateCoordinateCutoff_tendsto x)
  simpa only [extendedFiniteFrameOperator, add_apply, frameOperator,
    ContinuousLinearMap.comp_apply, add_zero] using hframe.add hcomplement

/-- Every extended finite frame operator is self-adjoint. -/
private theorem extendedFiniteFrameOperator_isSelfAdjoint
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    IsSelfAdjoint (extendedFiniteFrameOperator omega N) :=
  (frameOperator_positive
      (concreteEmbeddedFiniteAnalysis omega N)).isSelfAdjoint.add
    ((IsSelfAdjoint.one (State →L[ℂ] State)).sub
      (stateCoordinateCutoff_isSelfAdjoint N))

/-- A convenient common upper endpoint for all finite spectra and the limit
spectrum. -/
def finiteFrameSpectralUpper (omega : AdmissibleInfinitePartition) : ℝ :=
  ‖concreteAnalysisOperator omega‖ * ‖concreteAnalysisOperator omega‖ + 2

private theorem extendedFiniteFrameOperator_norm_le
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    ‖extendedFiniteFrameOperator omega N‖ ≤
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
    ‖extendedFiniteFrameOperator omega N‖ ≤
        ‖frameOperator (concreteEmbeddedFiniteAnalysis omega N)‖ +
          ‖1 - stateCoordinateCutoff N‖ := norm_add_le _ _
    _ ≤ ‖concreteEmbeddedFiniteAnalysis omega N‖ *
          ‖concreteEmbeddedFiniteAnalysis omega N‖ + (1 + 1) := by
      rw [frameOperator, ContinuousLinearMap.norm_adjoint_comp_self]
      exact add_le_add le_rfl hcomplement
    _ ≤ finiteFrameSpectralUpper omega := by
      dsimp [finiteFrameSpectralUpper]
      exact add_le_add
        (mul_self_le_mul_self (norm_nonneg _)
          (concreteEmbeddedFiniteAnalysis_norm_le omega N)) (by norm_num)

private theorem frameOperator_norm_le_finiteFrameSpectralUpper
    (omega : AdmissibleInfinitePartition) :
    ‖frameOperator (concreteAnalysisOperator omega)‖ ≤
      finiteFrameSpectralUpper omega := by
  rw [frameOperator, ContinuousLinearMap.norm_adjoint_comp_self]
  dsimp [finiteFrameSpectralUpper]
  linarith

/-- The finite lower frame estimate applies to the cutoff of every ambient
state, and the section itself is unchanged by inserting that cutoff twice. -/
private theorem concreteEmbeddedFiniteAnalysis_lower_on_cutoff
    (omega : AdmissibleInfinitePartition) (N : ℕ) (x : State) :
    (1 / 2 : ℝ) * ‖stateCoordinateCutoff N x‖ ^ 2 ≤
      ‖concreteEmbeddedFiniteAnalysis omega N x‖ ^ 2 := by
  let px : FiniteState N := ⟨stateCoordinateCutoff N x, by
    intro n hn
    simp [stateCoordinateCutoff, hn]⟩
  have hlower := concreteEmbeddedFiniteAnalysis_lower omega px
  have hP := DFunLike.congr_fun (stateCoordinateCutoff_idempotent N) x
  change stateCoordinateCutoff N (stateCoordinateCutoff N x) =
    stateCoordinateCutoff N x at hP
  have hsection : concreteEmbeddedFiniteAnalysis omega N
      (stateCoordinateCutoff N x) =
      concreteEmbeddedFiniteAnalysis omega N x := by
    simp only [concreteEmbeddedFiniteAnalysis_apply]
    rw [hP]
  change (1 / 2 : ℝ) * ‖stateCoordinateCutoff N x‖ ^ 2 ≤
    ‖concreteEmbeddedFiniteAnalysis omega N
      (stateCoordinateCutoff N x)‖ ^ 2 at hlower
  rwa [hsection] at hlower

/-- Quadratic form of the extended finite frame operator. -/
private theorem extendedFiniteFrameOperator_re_inner
    (omega : AdmissibleInfinitePartition) (N : ℕ) (x : State) :
    RCLike.re ⟪extendedFiniteFrameOperator omega N x, x⟫_ℂ =
      ‖concreteEmbeddedFiniteAnalysis omega N x‖ ^ 2 +
        ‖(1 - stateCoordinateCutoff N) x‖ ^ 2 := by
  simp only [extendedFiniteFrameOperator, add_apply, inner_add_left, map_add]
  rw [frameOperator_re_inner,
    stateCoordinateCutoff_complement_re_inner]

/-- Uniform coercivity of every common-space extended finite frame operator. -/
private theorem extendedFiniteFrameOperator_lower_energy
    (omega : AdmissibleInfinitePartition) (N : ℕ) (x : State) :
    (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤
      RCLike.re ⟪extendedFiniteFrameOperator omega N x, x⟫_ℂ := by
  rw [extendedFiniteFrameOperator_re_inner]
  have hlower := concreteEmbeddedFiniteAnalysis_lower_on_cutoff omega N x
  have hpyth := stateCoordinateCutoff_pythagorean N x
  nlinarith [sq_nonneg ‖(1 - stateCoordinateCutoff N) x‖]

/-- Loewner-order form of the common lower spectral endpoint `1/2`. -/
private theorem extendedFiniteFrameOperator_lower
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    algebraMap ℝ (State →L[ℂ] State) (1 / 2 : ℝ) ≤
      extendedFiniteFrameOperator omega N := by
  rw [ContinuousLinearMap.le_def,
    ContinuousLinearMap.isPositive_def']
  constructor
  · apply (extendedFiniteFrameOperator_isSelfAdjoint omega N).sub
    have hscalar : IsSelfAdjoint
        (algebraMap ℂ (State →L[ℂ] State)
          (algebraMap ℝ ℂ (1 / 2 : ℝ))) :=
      IsSelfAdjoint.algebraMap _
        (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all (1 / 2 : ℝ)))
    simpa only [← IsScalarTower.algebraMap_apply ℝ ℂ
      (State →L[ℂ] State)] using hscalar
  · intro x
    have hlower := extendedFiniteFrameOperator_lower_energy omega N x
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (State →L[ℂ] State),
      Algebra.algebraMap_eq_smul_one]
    simp only [sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, map_sub]
    simpa [inner_smul_left, inner_self_eq_norm_sq,
      ← Complex.ofReal_pow] using
      (sub_nonneg.mpr hlower)

/-- The limiting infinite frame operator has the same lower endpoint. -/
private theorem concreteFrameOperator_lower :
    ∀ omega : AdmissibleInfinitePartition,
    algebraMap ℝ (State →L[ℂ] State) (1 / 2 : ℝ) ≤
      frameOperator (concreteAnalysisOperator omega) := by
  intro omega
  rw [ContinuousLinearMap.le_def,
    ContinuousLinearMap.isPositive_def']
  constructor
  · apply (frameOperator_positive
      (concreteAnalysisOperator omega)).isSelfAdjoint.sub
    have hscalar : IsSelfAdjoint
        (algebraMap ℂ (State →L[ℂ] State)
          (algebraMap ℝ ℂ (1 / 2 : ℝ))) :=
      IsSelfAdjoint.algebraMap _
        (IsSelfAdjoint.algebraMap _ (IsSelfAdjoint.all (1 / 2 : ℝ)))
    simpa only [← IsScalarTower.algebraMap_apply ℝ ℂ
      (State →L[ℂ] State)] using hscalar
  · intro x
    have hlower := (concreteAnalysisOperator_norm_sq_bounds omega x).1
    rw [ContinuousLinearMap.reApplyInnerSelf_apply]
    rw [IsScalarTower.algebraMap_apply ℝ ℂ (State →L[ℂ] State),
      Algebra.algebraMap_eq_smul_one]
    simp only [sub_apply, smul_apply, one_apply_eq_self,
      inner_sub_left, map_sub]
    rw [frameOperator_re_inner]
    simpa [inner_smul_left, inner_self_eq_norm_sq,
      ← Complex.ofReal_pow] using
      (sub_nonneg.mpr hlower)

private theorem extendedFiniteFrameOperator_nonneg
    (omega : AdmissibleInfinitePartition) (N : ℕ) :
    0 ≤ extendedFiniteFrameOperator omega N := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  apply (frameOperator_positive
    (concreteEmbeddedFiniteAnalysis omega N)).add
  have hId : IsIdempotentElem (1 - stateCoordinateCutoff N) :=
    stateCoordinateCutoff_complement_idempotent N
  exact ContinuousLinearMap.IsIdempotentElem.isPositive_iff_isSelfAdjoint hId |>.mpr
    ((IsSelfAdjoint.one (State →L[ℂ] State)).sub
      (stateCoordinateCutoff_isSelfAdjoint N))

/-- The former conditional CFC input is now a theorem: the extended inverse
square roots converge strongly to the inverse square root of the infinite
frame operator. -/
theorem extendedFiniteInverseSqrt_tendsto
    (omega : AdmissibleInfinitePartition) (x : State) :
    Tendsto (fun N ↦ extendedFiniteInverseSqrt omega N x) atTop
      (nhds (inverseSqrtFrame (concreteAnalysisOperator omega) x)) := by
  letI : ContinuousFunctionalCalculus ℝ
      (State →L[ℂ] State) IsSelfAdjoint :=
    IsSelfAdjoint.instContinuousFunctionalCalculus
  let f : ℝ → ℝ := fun t ↦ t ^ (-(1 / 2 : ℝ))
  have hf : ContinuousOn f
      (Set.Icc (1 / 2 : ℝ) (finiteFrameSpectralUpper omega)) := by
    intro t ht
    exact (Real.continuousAt_rpow_const t (-(1 / 2 : ℝ))
      (Or.inl (by linarith [ht.1]))).continuousWithinAt
  have hcfc := cfc_strong_tendsto_of_common_bounds
    (fun N ↦ extendedFiniteFrameOperator omega N)
    (frameOperator (concreteAnalysisOperator omega))
    (1 / 2 : ℝ) (finiteFrameSpectralUpper omega)
    (extendedFiniteFrameOperator_isSelfAdjoint omega)
    (frameOperator_positive
      (concreteAnalysisOperator omega)).isSelfAdjoint
    (extendedFiniteFrameOperator_lower omega)
    (concreteFrameOperator_lower omega)
    (extendedFiniteFrameOperator_norm_le omega)
    (frameOperator_norm_le_finiteFrameSpectralUpper omega)
    (extendedFiniteFrameOperator_tendsto omega) f hf x
  change Tendsto
    (fun N ↦ CFC.rpow (extendedFiniteFrameOperator omega N)
      (-(1 / 2 : ℝ)) x) atTop
    (nhds (CFC.rpow (frameOperator (concreteAnalysisOperator omega))
      (-(1 / 2 : ℝ)) x))
  convert hcfc using 1
  · funext N
    change ((extendedFiniteFrameOperator omega N) ^
      (-(1 / 2 : ℝ))) x = (cfc f
        (extendedFiniteFrameOperator omega N)) x
    rw [CFC.rpow_eq_cfc_real
      (extendedFiniteFrameOperator_nonneg omega N)]
  · apply congrArg nhds
    change ((frameOperator (concreteAnalysisOperator omega)) ^
      (-(1 / 2 : ℝ))) x = (cfc f
        (frameOperator (concreteAnalysisOperator omega))) x
    rw [CFC.rpow_eq_cfc_real
      ((ContinuousLinearMap.nonneg_iff_isPositive _).2
        (frameOperator_positive (concreteAnalysisOperator omega)))]

/-- Compatibility form of `ABGF-FS-003`: strong convergence of the extended
inverse square roots implies convergence of the normalized analyses.  The
hypothesis is discharged by `extendedFiniteInverseSqrt_tendsto` above. -/
theorem concreteEmbeddedCanonicalAnalysis_tendsto_of_extendedInverseSqrt_tendsto
    (omega : AdmissibleInfinitePartition)
    (hCFC : ∀ f : State,
      Tendsto (fun N => extendedFiniteInverseSqrt omega N f) atTop
        (𝓝 (inverseSqrtFrame (concreteAnalysisOperator omega) f)))
    (f : State) :
    Tendsto (fun N => concreteEmbeddedCanonicalAnalysis omega N f) atTop
      (𝓝 (canonicalAnalysis (concreteAnalysisOperator omega) f)) := by
  let T : State →L[ℂ] ConcreteAnalysisSpace :=
    concreteAnalysisOperator omega
  let R : State →L[ℂ] State := inverseSqrtFrame T
  have hsection (N : ℕ) (x : State) :
      ‖concreteEmbeddedFiniteAnalysis omega N x‖ ≤ ‖T‖ * ‖x‖ := by
    rw [concreteEmbeddedFiniteAnalysis_apply]
    calc
      ‖concreteCoefficientCutoff N
          (T (stateCoordinateCutoff N x))‖ ≤
          ‖T (stateCoordinateCutoff N x)‖ :=
        concreteCoefficientCutoff_contracts N _
      _ ≤ ‖T‖ * ‖stateCoordinateCutoff N x‖ := T.le_opNorm _
      _ ≤ ‖T‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left
          (stateCoordinateCutoff_contracts N x) (norm_nonneg T)
  have hdelta :
      Tendsto
        (fun N => extendedFiniteInverseSqrt omega N f - R f)
        atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℕ => R f) atTop (𝓝 (R f)) :=
      tendsto_const_nhds
    simpa only [T, R, sub_self] using (hCFC f).sub hconst
  have hmajorant :
      Tendsto
        (fun N => ‖T‖ *
          ‖extendedFiniteInverseSqrt omega N f - R f‖)
        atTop (𝓝 0) := by
    simpa only [mul_zero, norm_zero] using hdelta.norm.const_mul ‖T‖
  have hvarying :
      Tendsto
        (fun N => concreteEmbeddedFiniteAnalysis omega N
          (extendedFiniteInverseSqrt omega N f - R f))
        atTop (𝓝 0) :=
    squeeze_zero_norm
      (fun N => hsection N
        (extendedFiniteInverseSqrt omega N f - R f))
      hmajorant
  have hfixed :
      Tendsto
        (fun N => concreteEmbeddedFiniteAnalysis omega N (R f))
        atTop (𝓝 (T (R f))) := by
    simpa only [T, R] using
      concreteEmbeddedFiniteAnalysis_tendsto omega (R f)
  simpa only [concreteEmbeddedCanonicalAnalysis,
    ContinuousLinearMap.comp_apply, canonicalAnalysis, T, R, map_sub,
    sub_add_cancel, zero_add] using hvarying.add hfixed

/-- `ABGF-FS-003`, unconditional: the embedded normalized finite analyses
converge strongly to the concrete canonical Parseval analysis. -/
theorem concreteEmbeddedCanonicalAnalysis_tendsto
    (omega : AdmissibleInfinitePartition) (f : State) :
    Tendsto (fun N ↦ concreteEmbeddedCanonicalAnalysis omega N f) atTop
      (nhds (canonicalAnalysis (concreteAnalysisOperator omega) f)) :=
  concreteEmbeddedCanonicalAnalysis_tendsto_of_extendedInverseSqrt_tendsto
    omega (extendedFiniteInverseSqrt_tendsto omega) f

end GreenFrame.Concrete
