import GreenFrame.Concrete.Finite.CoordinateCutoffs
import GreenFrame.Concrete.Finite.L2ProductCutoff

/-!
# Concrete finite coordinate-cutoff maps

This checkpoint packages every literal finite mask, the nested coefficient
cutoff, and the seed-residual projection used in `ABGF-FS-001`.
-/

noncomputable section

open scoped ENNReal InnerProductSpace lp

namespace GreenFrame.Concrete

noncomputable def stateCoordinateCutoff (N : ℕ) : State →L[ℂ] State :=
  l2CoordinateMaskCLM (stateIndexRetained N)

noncomputable def residualCoordinateCutoff (N : ℕ) :
    ResidualSpace →L[ℂ] ResidualSpace :=
  l2CoordinateMaskCLM (residualEventRetained N)

noncomputable def depthOneCoordinateCutoff (N : ℕ) :
    DepthOneGreenSpace →L[ℂ] DepthOneGreenSpace :=
  l2CoordinateMaskCLM (depthOneEventRetained N)

noncomputable def bulkCoordinateCutoff (N : ℕ) :
    BulkGreenSpace →L[ℂ] BulkGreenSpace :=
  l2CoordinateMaskCLM (bulkEventRetained N)

noncomputable def seedResidualCoordinateCutoff (N : ℕ) :
    SeedResidualSpace →L[ℂ] SeedResidualSpace :=
  l2ProductMap (ContinuousLinearMap.id ℂ ℂ) (residualCoordinateCutoff N)

noncomputable def externalCoordinateCutoff (N : ℕ) :
    ConcreteExternalSpace →L[ℂ] ConcreteExternalSpace :=
  l2ProductMap (seedResidualCoordinateCutoff N) (depthOneCoordinateCutoff N)

noncomputable def concreteCoefficientCutoff (N : ℕ) :
    ConcreteAnalysisSpace →L[ℂ] ConcreteAnalysisSpace :=
  l2ProductMap (externalCoordinateCutoff N) (bulkCoordinateCutoff N)

/-- Projection from the full paper codomain onto seed plus residual. -/
noncomputable def concreteSeedResidualProjection :
    ConcreteAnalysisSpace →L[ℂ] SeedResidualSpace :=
  (l2FirstProjection (E := SeedResidualSpace) (B := DepthOneGreenSpace)).comp
    (l2FirstProjection (E := ConcreteExternalSpace) (B := BulkGreenSpace))

theorem stateCoordinateCutoff_contracts (N : ℕ) (f : State) :
    ‖stateCoordinateCutoff N f‖ ≤ ‖f‖ :=
  l2CoordinateMask_norm_le (stateIndexRetained N) f

theorem concreteCoefficientCutoff_contracts
    (N : ℕ) (y : ConcreteAnalysisSpace) :
    ‖concreteCoefficientCutoff N y‖ ≤ ‖y‖ := by
  have hres (x : ResidualSpace) : ‖residualCoordinateCutoff N x‖ ≤ ‖x‖ :=
    l2CoordinateMask_norm_le (residualEventRetained N) x
  have hdepth (x : DepthOneGreenSpace) : ‖depthOneCoordinateCutoff N x‖ ≤ ‖x‖ :=
    l2CoordinateMask_norm_le (depthOneEventRetained N) x
  have hbulk (x : BulkGreenSpace) : ‖bulkCoordinateCutoff N x‖ ≤ ‖x‖ :=
    l2CoordinateMask_norm_le (bulkEventRetained N) x
  have hseedResidual (w : SeedResidualSpace) : ‖seedResidualCoordinateCutoff N w‖ ≤ ‖w‖ :=
    l2ProductMap_norm_le (ContinuousLinearMap.id ℂ ℂ) (residualCoordinateCutoff N) (fun _ => le_rfl) hres w
  have hexternal (z : ConcreteExternalSpace) : ‖externalCoordinateCutoff N z‖ ≤ ‖z‖ :=
    l2ProductMap_norm_le (seedResidualCoordinateCutoff N) (depthOneCoordinateCutoff N) hseedResidual hdepth z
  exact l2ProductMap_norm_le (externalCoordinateCutoff N) (bulkCoordinateCutoff N) hexternal hbulk y

theorem concreteSeedResidualProjection_contracts
    (y : ConcreteAnalysisSpace) :
    ‖concreteSeedResidualProjection y‖ ≤ ‖y‖ := by
  exact (l2FirstProjection_norm_le
    ((l2FirstProjection (E := ConcreteExternalSpace)
      (B := BulkGreenSpace)) y)).trans
    (l2FirstProjection_norm_le y)

theorem stateCoordinateCutoff_idempotent (N : ℕ) :
    (stateCoordinateCutoff N).comp (stateCoordinateCutoff N) =
      stateCoordinateCutoff N :=
  l2CoordinateMask_idempotent (stateIndexRetained N)

theorem concreteCoefficientCutoff_idempotent (N : ℕ) :
    (concreteCoefficientCutoff N).comp (concreteCoefficientCutoff N) =
      concreteCoefficientCutoff N := by
  apply l2ProductMap_idempotent
  · apply l2ProductMap_idempotent
    · apply l2ProductMap_idempotent
      · rfl
      · exact l2CoordinateMask_idempotent (residualEventRetained N)
    · exact l2CoordinateMask_idempotent (depthOneEventRetained N)
  · exact l2CoordinateMask_idempotent (bulkEventRetained N)

theorem stateCoordinateCutoff_isSelfAdjoint (N : ℕ) :
    IsSelfAdjoint (stateCoordinateCutoff N) :=
  l2CoordinateMask_isSelfAdjoint (stateIndexRetained N)

private theorem residualCoordinateCutoff_isSelfAdjoint (N : ℕ) :
    IsSelfAdjoint (residualCoordinateCutoff N) :=
  l2CoordinateMask_isSelfAdjoint (residualEventRetained N)

private theorem depthOneCoordinateCutoff_isSelfAdjoint (N : ℕ) :
    IsSelfAdjoint (depthOneCoordinateCutoff N) :=
  l2CoordinateMask_isSelfAdjoint (depthOneEventRetained N)

private theorem bulkCoordinateCutoff_isSelfAdjoint (N : ℕ) :
    IsSelfAdjoint (bulkCoordinateCutoff N) :=
  l2CoordinateMask_isSelfAdjoint (bulkEventRetained N)

private theorem seedResidualCoordinateCutoff_isSelfAdjoint (N : ℕ) :
    IsSelfAdjoint (seedResidualCoordinateCutoff N) :=
  l2ProductMap_isSelfAdjoint _ _ (by
      apply LinearMap.IsSymmetric.isSelfAdjoint
      intro x y
      rfl)
    (residualCoordinateCutoff_isSelfAdjoint N)

private theorem externalCoordinateCutoff_isSelfAdjoint (N : ℕ) :
    IsSelfAdjoint (externalCoordinateCutoff N) :=
  l2ProductMap_isSelfAdjoint _ _
    (seedResidualCoordinateCutoff_isSelfAdjoint N)
    (depthOneCoordinateCutoff_isSelfAdjoint N)

theorem concreteCoefficientCutoff_isSelfAdjoint (N : ℕ) :
    IsSelfAdjoint (concreteCoefficientCutoff N) :=
  l2ProductMap_isSelfAdjoint _ _
    (externalCoordinateCutoff_isSelfAdjoint N)
    (bulkCoordinateCutoff_isSelfAdjoint N)

@[simp]
theorem stateCoordinateCutoff_adjoint (N : ℕ) :
    (stateCoordinateCutoff N).adjoint = stateCoordinateCutoff N :=
  (stateCoordinateCutoff_isSelfAdjoint N).adjoint_eq

@[simp]
theorem concreteCoefficientCutoff_adjoint (N : ℕ) :
    (concreteCoefficientCutoff N).adjoint = concreteCoefficientCutoff N :=
  (concreteCoefficientCutoff_isSelfAdjoint N).adjoint_eq

/-- The complementary state cutoff is again a projection. -/
theorem stateCoordinateCutoff_complement_idempotent (N : ℕ) :
    (1 - stateCoordinateCutoff N).comp (1 - stateCoordinateCutoff N) =
      1 - stateCoordinateCutoff N := by
  apply ContinuousLinearMap.ext
  intro x
  have hP := DFunLike.congr_fun (stateCoordinateCutoff_idempotent N) x
  change stateCoordinateCutoff N (stateCoordinateCutoff N x) =
    stateCoordinateCutoff N x at hP
  change x - stateCoordinateCutoff N x -
      stateCoordinateCutoff N (x - stateCoordinateCutoff N x) =
    x - stateCoordinateCutoff N x
  rw [map_sub, hP]
  abel

/-- Retained and discarded state coordinates are orthogonal. -/
private theorem stateCoordinateCutoff_inner_complement
    (N : ℕ) (x : State) :
    ⟪stateCoordinateCutoff N x, (1 - stateCoordinateCutoff N) x⟫_ℂ = 0 := by
  have hP := DFunLike.congr_fun (stateCoordinateCutoff_idempotent N) x
  change stateCoordinateCutoff N (stateCoordinateCutoff N x) =
    stateCoordinateCutoff N x at hP
  have hzero : stateCoordinateCutoff N
      ((1 - stateCoordinateCutoff N) x) = 0 := by
    change stateCoordinateCutoff N
      (x - stateCoordinateCutoff N x) = 0
    rw [map_sub, hP, sub_self]
  have hs := (stateCoordinateCutoff_isSelfAdjoint N).isSymmetric
    x ((1 - stateCoordinateCutoff N) x)
  change ⟪stateCoordinateCutoff N x,
      (1 - stateCoordinateCutoff N) x⟫_ℂ =
    ⟪x, stateCoordinateCutoff N ((1 - stateCoordinateCutoff N) x)⟫_ℂ at hs
  simpa only [hzero, inner_zero_right] using hs

/-- Exact Pythagorean decomposition for the state cutoff. -/
theorem stateCoordinateCutoff_pythagorean
    (N : ℕ) (x : State) :
    ‖stateCoordinateCutoff N x‖ ^ 2 +
        ‖(1 - stateCoordinateCutoff N) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have hsum : stateCoordinateCutoff N x +
      (1 - stateCoordinateCutoff N) x = x := by
    change stateCoordinateCutoff N x +
      (x - stateCoordinateCutoff N x) = x
    abel
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (stateCoordinateCutoff N x) ((1 - stateCoordinateCutoff N) x)
    (stateCoordinateCutoff_inner_complement N x)
  rw [hsum] at hpyth
  simpa only [pow_two] using hpyth.symm

/-- The quadratic form of the complementary projection is its squared
norm. -/
theorem stateCoordinateCutoff_complement_re_inner
    (N : ℕ) (x : State) :
    RCLike.re ⟪(1 - stateCoordinateCutoff N) x, x⟫_ℂ =
      ‖(1 - stateCoordinateCutoff N) x‖ ^ 2 := by
  let Q : State →L[ℂ] State := 1 - stateCoordinateCutoff N
  have hQadj : Q.adjoint = Q :=
    ((IsSelfAdjoint.one (State →L[ℂ] State)).sub
      (stateCoordinateCutoff_isSelfAdjoint N)).adjoint_eq
  have hQid : Q.comp Q = Q :=
    stateCoordinateCutoff_complement_idempotent N
  have hQidx := DFunLike.congr_fun hQid x
  change Q (Q x) = Q x at hQidx
  have hadj := Q.adjoint_inner_left x (Q x)
  rw [hQadj, hQidx] at hadj
  change RCLike.re ⟪Q x, x⟫_ℂ = ‖Q x‖ ^ 2
  rw [hadj, inner_self_eq_norm_sq]

end GreenFrame.Concrete
