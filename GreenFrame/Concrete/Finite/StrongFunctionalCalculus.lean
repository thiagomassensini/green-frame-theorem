import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Strong continuous functional calculus on a common spectral interval

The norm-continuity theorem for the continuous functional calculus does not
apply to finite sections, whose coordinate projections converge only
strongly.  This file records the sequential strong substitute needed here:
uniformly bounded products and polynomials preserve strong convergence, and
Weierstrass approximation upgrades this to continuous real functions on a
fixed compact interval containing every spectrum.
-/

noncomputable section

open scoped InnerProduct InnerProductSpace Topology
open Filter

namespace GreenFrame.Concrete

/-- Products preserve sequential strong convergence when the left factors
have a common operator-norm bound. -/
theorem strong_comp_tendsto
    {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : ℕ → F →L[ℂ] G) (B : ℕ → E →L[ℂ] F)
    (A₀ : F →L[ℂ] G) (B₀ : E →L[ℂ] F)
    (C : ℝ)
    (hA_bound : ∀ N, ‖A N‖ ≤ C)
    (hA : ∀ x, Tendsto (fun N ↦ A N x) atTop (nhds (A₀ x)))
    (hB : ∀ x, Tendsto (fun N ↦ B N x) atTop (nhds (B₀ x)))
    (x : E) :
    Tendsto (fun N ↦ (A N).comp (B N) x) atTop
      (nhds (A₀ (B₀ x))) := by
  have hBdelta :
      Tendsto (fun N ↦ B N x - B₀ x) atTop (nhds 0) := by
    simpa only [sub_self] using (hB x).sub
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ B₀ x) atTop (nhds (B₀ x)))
  have hmajor :
      Tendsto (fun N ↦ C * ‖B N x - B₀ x‖) atTop (nhds 0) := by
    simpa only [mul_zero, norm_zero] using hBdelta.norm.const_mul C
  have hleft :
      Tendsto (fun N ↦ A N (B N x - B₀ x)) atTop (nhds 0) :=
    squeeze_zero_norm (fun N ↦ by
      calc
        ‖A N (B N x - B₀ x)‖ ≤ ‖A N‖ * ‖B N x - B₀ x‖ :=
          (A N).le_opNorm _
        _ ≤ C * ‖B N x - B₀ x‖ :=
          mul_le_mul_of_nonneg_right (hA_bound N) (norm_nonneg _)) hmajor
  have hright :
      Tendsto (fun N ↦ A N (B₀ x) - A₀ (B₀ x)) atTop (nhds 0) := by
    simpa only [sub_self] using (hA (B₀ x)).sub
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ A₀ (B₀ x)) atTop (nhds (A₀ (B₀ x))))
  have hdelta :
      Tendsto (fun N ↦ A N (B N x) - A₀ (B₀ x)) atTop (nhds 0) := by
    convert hleft.add hright using 1
    · funext N
      simp only [map_sub]
      abel
    · simp
  convert hdelta.add tendsto_const_nhds using 1
  · funext N
    simp only [ContinuousLinearMap.comp_apply]
    abel
  · simp

variable {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Every fixed operator polynomial preserves sequential strong convergence
under a common norm bound. -/
private theorem strong_pow_tendsto
    (A : ℕ → H →L[ℂ] H) (A₀ : H →L[ℂ] H)
    (C : ℝ)
    (hA_bound : ∀ N, ‖A N‖ ≤ C)
    (hA : ∀ x, Tendsto (fun N ↦ A N x) atTop (nhds (A₀ x))) :
    ∀ k x, Tendsto (fun N ↦ ((A N) ^ k) x) atTop (nhds ((A₀ ^ k) x)) := by
  intro k
  induction k with
  | zero =>
      intro x
      convert (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ x) atTop (nhds x)) using 1 <;> simp
  | succ k hk =>
      intro x
      convert strong_comp_tendsto A (fun N ↦ (A N) ^ k) A₀ (A₀ ^ k)
        C hA_bound hA hk x using 1
      · funext N
        rw [pow_succ']
        rfl
      · rw [pow_succ']
        rfl

/-- Evaluation of a fixed real polynomial preserves strong convergence. -/
private theorem strong_aeval_tendsto
    (A : ℕ → H →L[ℂ] H) (A₀ : H →L[ℂ] H)
    (C : ℝ)
    (hA_bound : ∀ N, ‖A N‖ ≤ C)
    (hA : ∀ x, Tendsto (fun N ↦ A N x) atTop (nhds (A₀ x)))
    (p : Polynomial ℝ) (x : H) :
    Tendsto (fun N ↦ Polynomial.aeval (A N) p x) atTop
      (nhds (Polynomial.aeval A₀ p x)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simpa using hp.add hq
  | monomial k c =>
      have hp := strong_pow_tendsto A A₀ C hA_bound hA k x
      simpa [Polynomial.aeval_monomial, Algebra.smul_def] using hp.const_smul c

private theorem spectrum_subset_Icc_of_lower_norm
    [CompleteSpace H]
    (A : H →L[ℂ] H) (a b : ℝ)
    (hA : IsSelfAdjoint A)
    (hlower : algebraMap ℝ (H →L[ℂ] H) a ≤ A)
    (hnorm : ‖A‖ ≤ b) :
    spectrum ℝ A ⊆ Set.Icc a b := by
  intro t ht
  constructor
  · exact (algebraMap_le_iff_le_spectrum (r := a) (a := A) hA).mp
      hlower t ht
  · have hupper : A ≤ algebraMap ℝ (H →L[ℂ] H) b :=
      hA.le_algebraMap_norm_self.trans <|
        algebraMap_mono (H →L[ℂ] H) hnorm
    exact (le_algebraMap_iff_spectrum_le (r := b) (a := A) hA).mp
      hupper t ht

/-- Sequential strong continuity of the real continuous functional calculus
on a common compact spectral interval.  This is the strong-topology analogue
of norm-continuity used by the finite-section argument. -/
theorem cfc_strong_tendsto_of_common_bounds
    [CompleteSpace H]
    (A : ℕ → H →L[ℂ] H) (A₀ : H →L[ℂ] H)
    (a b : ℝ)
    (hself : ∀ N, IsSelfAdjoint (A N))
    (hself₀ : IsSelfAdjoint A₀)
    (hlower : ∀ N, algebraMap ℝ (H →L[ℂ] H) a ≤ A N)
    (hlower₀ : algebraMap ℝ (H →L[ℂ] H) a ≤ A₀)
    (hnorm : ∀ N, ‖A N‖ ≤ b)
    (hnorm₀ : ‖A₀‖ ≤ b)
    (hstrong : ∀ x, Tendsto (fun N ↦ A N x) atTop (nhds (A₀ x)))
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Icc a b))
    (x : H) :
    Tendsto (fun N ↦ cfc f (A N) x) atTop (nhds (cfc f A₀ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hx : x = 0
  · subst x
    exact ⟨0, fun _ _ ↦ by simpa using hε⟩
  have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let δ : ℝ := ε / (3 * ‖x‖)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hxnorm)
  obtain ⟨p, hp⟩ :=
    exists_polynomial_near_of_continuousOn a b f hf δ hδ
  have hspec (N : ℕ) : spectrum ℝ (A N) ⊆ Set.Icc a b :=
    spectrum_subset_Icc_of_lower_norm (A N) a b (hself N)
      (hlower N) (hnorm N)
  have hspec₀ : spectrum ℝ A₀ ⊆ Set.Icc a b :=
    spectrum_subset_Icc_of_lower_norm A₀ a b hself₀ hlower₀ hnorm₀
  have happrox (D : H →L[ℂ] H) (hD : IsSelfAdjoint D)
      (hspecD : spectrum ℝ D ⊆ Set.Icc a b) :
      ‖cfc f D - Polynomial.aeval D p‖ < δ := by
    rw [← cfc_polynomial p D hD,
      ← cfc_sub f p.eval D (hf.mono hspecD) p.continuousOn]
    apply norm_cfc_lt hδ
    intro t ht
    simpa [Real.norm_eq_abs, abs_sub_comm] using hp t (hspecD ht)
  have hpoly := strong_aeval_tendsto A A₀ b hnorm hstrong p x
  rw [Metric.tendsto_atTop] at hpoly
  obtain ⟨N₀, hN₀⟩ := hpoly (ε / 3) (by linarith)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have hleft :
      dist (cfc f (A N) x) (Polynomial.aeval (A N) p x) < ε / 3 := by
    rw [dist_eq_norm]
    change ‖(cfc f (A N) - Polynomial.aeval (A N) p) x‖ < ε / 3
    calc
      ‖(cfc f (A N) - Polynomial.aeval (A N) p) x‖ ≤
          ‖cfc f (A N) - Polynomial.aeval (A N) p‖ * ‖x‖ :=
        (cfc f (A N) - Polynomial.aeval (A N) p).le_opNorm x
      _ < δ * ‖x‖ :=
        mul_lt_mul_of_pos_right (happrox (A N) (hself N) (hspec N)) hxnorm
      _ = ε / 3 := by
        dsimp [δ]
        field_simp
  have hright :
      dist (Polynomial.aeval A₀ p x) (cfc f A₀ x) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    change ‖(cfc f A₀ - Polynomial.aeval A₀ p) x‖ < ε / 3
    calc
      ‖(cfc f A₀ - Polynomial.aeval A₀ p) x‖ ≤
          ‖cfc f A₀ - Polynomial.aeval A₀ p‖ * ‖x‖ :=
        (cfc f A₀ - Polynomial.aeval A₀ p).le_opNorm x
      _ < δ * ‖x‖ :=
        mul_lt_mul_of_pos_right (happrox A₀ hself₀ hspec₀) hxnorm
      _ = ε / 3 := by
        dsimp [δ]
        field_simp
  calc
    dist (cfc f (A N) x) (cfc f A₀ x) ≤
        dist (cfc f (A N) x) (Polynomial.aeval (A N) p x) +
          dist (Polynomial.aeval (A N) p x) (cfc f A₀ x) :=
      dist_triangle _ _ _
    _ ≤ dist (cfc f (A N) x) (Polynomial.aeval (A N) p x) +
        (dist (Polynomial.aeval (A N) p x) (Polynomial.aeval A₀ p x) +
          dist (Polynomial.aeval A₀ p x) (cfc f A₀ x)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) :=
      add_lt_add hleft (add_lt_add (hN₀ N hN) hright)
    _ = ε := by ring

end GreenFrame.Concrete
