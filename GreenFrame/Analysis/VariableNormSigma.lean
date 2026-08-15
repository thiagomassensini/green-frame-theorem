import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.PNat.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic

/-!
# Variable norms and the positional sigma direction

This module formalizes the exact algebraic and differential core of the
variable-norm investigation.  It distinguishes three operations:

* measuring one fixed resultant with a positive-definite quadratic form;
* changing the exponent law that converts amplitude into energy;
* changing the readout itself.

The numerical continuation experiments are not premises of this file.

The positional mass law `base^(-depth)` is treated as prior arithmetic data:
this module does not choose that law in order to obtain `sigma = 1/2`.  It
classifies which amplitude-to-energy deformations remain compatible after the
carry mass has already been fixed.  No prime predicate, named special
function, or special-function identity is used by its declarations or proofs.
-/

open scoped BigOperators Topology

namespace GreenFrame.VariableNormSigma

noncomputable section

/-! ## Positive-definite measurements preserve raw zeros -/

/-- Real coordinate vector of one complex resultant. -/
def complexCoordinateVector (z : ℂ) : Fin 2 → ℝ :=
  ![z.re, z.im]

/-- Measurement of a complex resultant by a real quadratic metric. -/
def quadraticMeasurement (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) : ℝ :=
  dotProduct (star (complexCoordinateVector z))
    (A.mulVec (complexCoordinateVector z))

private theorem complexCoordinateVector_eq_zero_iff (z : ℂ) :
    complexCoordinateVector z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply Complex.ext
    · simpa [complexCoordinateVector] using congrFun h 0
    · simpa [complexCoordinateVector] using congrFun h 1
  · rintro rfl
    simp [complexCoordinateVector]

/-- A positive-definite quadratic metric vanishes exactly on the raw zero. -/
theorem quadraticMeasurement_eq_zero_iff
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosDef) (z : ℂ) :
    quadraticMeasurement A z = 0 ↔ z = 0 := by
  constructor
  · intro hzero
    by_contra hz
    have hvector : complexCoordinateVector z ≠ 0 :=
      mt (complexCoordinateVector_eq_zero_iff z).mp hz
    have hpositive : 0 < quadraticMeasurement A z := by
      simpa [quadraticMeasurement] using hA.dotProduct_mulVec_pos hvector
    exact (ne_of_gt hpositive) hzero
  · rintro rfl
    simp [quadraticMeasurement, complexCoordinateVector]

/-- Even a metric depending on `sigma` and `time` preserves the same raw zero
at every parameter, provided it remains positive definite. -/
theorem positiveDefiniteMeasurementFamily_zero_iff
    (metric : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (hmetric : ∀ sigma time, (metric sigma time).PosDef)
    (resultant : ℝ → ℝ → ℂ) (sigma time : ℝ) :
    quadraticMeasurement (metric sigma time) (resultant sigma time) = 0 ↔
      resultant sigma time = 0 :=
  quadraticMeasurement_eq_zero_iff (hmetric sigma time) _

/-- Raising the Euclidean norm to any positive real power changes its scale
but not its zero set. -/
def powerScoreNumerator (q : ℝ) (z : ℂ) : ℝ :=
  ‖z‖ ^ q

theorem powerScoreNumerator_eq_zero_iff
    {q : ℝ} (hq : 0 < q) (z : ℂ) :
    powerScoreNumerator q z = 0 ↔ z = 0 := by
  rw [powerScoreNumerator, Real.rpow_eq_zero (norm_nonneg z) hq.ne']
  exact norm_eq_zero

/-! ## The exact positional state and its two parameter derivatives -/

/-- Positive-coordinate logarithm used by the positional wave. -/
def positionalLog (n : ℕ+) : ℝ :=
  Real.log (n : ℕ)

/-- Complex exponent `-(sigma + i*time) log n`. -/
def positionalExponent (n : ℕ+) (sigma time : ℝ) : ℂ :=
  -(sigma : ℂ) * positionalLog n -
    Complex.I * (time : ℂ) * positionalLog n

/-- Positional wave with variable radial exponent. -/
def variableSigmaNativeState (n : ℕ+) (sigma time : ℝ) : ℂ :=
  Complex.exp (positionalExponent n sigma time)

/-- The exponential definition is exactly the advertised amplitude and real
rotation pair. -/
theorem variableSigmaNativeState_eq_trigonometric
    (n : ℕ+) (sigma time : ℝ) :
    variableSigmaNativeState n sigma time =
      ((((n : ℕ) : ℝ) ^ (-sigma) : ℝ) : ℂ) *
        ((Real.cos (-time * positionalLog n) : ℝ) +
          (Real.sin (-time * positionalLog n) : ℝ) * Complex.I) := by
  have hexponent : positionalExponent n sigma time =
      ((-sigma * positionalLog n : ℝ) : ℂ) +
        ((-time * positionalLog n : ℝ) : ℂ) * Complex.I := by
    simp [positionalExponent]
    ring
  rw [variableSigmaNativeState, hexponent, Complex.exp_add_mul_I]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  congr 1
  rw [Real.rpow_def_of_pos]
  · simp [positionalLog]
    apply congrArg Complex.exp
    ring
  · exact_mod_cast PNat.pos n

/-- Closed sigma derivative of one positional state. -/
def variableSigmaNativeStateSigmaDerivative
    (n : ℕ+) (sigma time : ℝ) : ℂ :=
  -(positionalLog n : ℂ) * variableSigmaNativeState n sigma time

/-- Closed time derivative of one positional state. -/
def variableSigmaNativeStateTimeDerivative
    (n : ℕ+) (sigma time : ℝ) : ℂ :=
  Complex.I * variableSigmaNativeStateSigmaDerivative n sigma time

theorem hasDerivAt_variableSigmaNativeState_sigma
    (n : ℕ+) (sigma time : ℝ) :
    HasDerivAt (fun radial => variableSigmaNativeState n radial time)
      (variableSigmaNativeStateSigmaDerivative n sigma time) sigma := by
  have hexponent :
      HasDerivAt (fun radial : ℝ => positionalExponent n radial time)
        (-(positionalLog n : ℂ)) sigma := by
    simpa [positionalExponent] using
      (((hasDerivAt_id sigma).ofReal_comp.neg.mul_const
        (positionalLog n : ℂ)).sub_const
          (Complex.I * (time : ℂ) * positionalLog n))
  simpa [variableSigmaNativeStateSigmaDerivative,
    variableSigmaNativeState, mul_comm] using hexponent.cexp

theorem hasDerivAt_variableSigmaNativeState_time
    (n : ℕ+) (sigma time : ℝ) :
    HasDerivAt (fun phase => variableSigmaNativeState n sigma phase)
      (variableSigmaNativeStateTimeDerivative n sigma time) time := by
  have hexponent :
      HasDerivAt (fun phase : ℝ => positionalExponent n sigma phase)
        (-Complex.I * positionalLog n) time := by
    simpa [positionalExponent, sub_eq_add_neg, add_comm, mul_assoc] using
      (((hasDerivAt_id time).ofReal_comp.const_mul (-Complex.I)).mul_const
        (positionalLog n : ℂ)).const_add
          (-(sigma : ℂ) * positionalLog n)
  have hstate := hexponent.cexp
  convert hstate using 1 <;>
    simp [variableSigmaNativeStateTimeDerivative,
      variableSigmaNativeStateSigmaDerivative, variableSigmaNativeState]
  all_goals ring

/-- The two closed derivatives differ by exactly one quarter-turn. -/
theorem variableSigmaNativeState_timeDerivative_eq_I_mul_sigmaDerivative
    (n : ℕ+) (sigma time : ℝ) :
    variableSigmaNativeStateTimeDerivative n sigma time =
      Complex.I * variableSigmaNativeStateSigmaDerivative n sigma time :=
  rfl

/-! ## Finite real stencils inherit the same identity -/

/-- One finite seed/bracket stencil with real coefficients. -/
structure FinitePositionalStencil where
  support : Finset ℕ+
  coefficient : ℕ+ → ℝ

/-- Raw complex resultant of a finite real stencil. -/
def FinitePositionalStencil.resultant
    (stencil : FinitePositionalStencil) (sigma time : ℝ) : ℂ :=
  ∑ n ∈ stencil.support,
    (stencil.coefficient n : ℂ) * variableSigmaNativeState n sigma time

/-- Closed sigma derivative of the finite resultant. -/
def FinitePositionalStencil.sigmaDerivative
    (stencil : FinitePositionalStencil) (sigma time : ℝ) : ℂ :=
  ∑ n ∈ stencil.support,
    (stencil.coefficient n : ℂ) *
      variableSigmaNativeStateSigmaDerivative n sigma time

/-- Closed time derivative of the finite resultant. -/
def FinitePositionalStencil.timeDerivative
    (stencil : FinitePositionalStencil) (sigma time : ℝ) : ℂ :=
  ∑ n ∈ stencil.support,
    (stencil.coefficient n : ℂ) *
      variableSigmaNativeStateTimeDerivative n sigma time

theorem FinitePositionalStencil.hasDerivAt_resultant_sigma
    (stencil : FinitePositionalStencil) (sigma time : ℝ) :
    HasDerivAt (fun radial => stencil.resultant radial time)
      (stencil.sigmaDerivative sigma time) sigma := by
  simpa only [FinitePositionalStencil.resultant,
    FinitePositionalStencil.sigmaDerivative, Finset.sum_apply] using
      (HasDerivAt.fun_sum fun n (_hn : n ∈ stencil.support) =>
        (hasDerivAt_variableSigmaNativeState_sigma n sigma time).const_mul
          (stencil.coefficient n : ℂ))

theorem FinitePositionalStencil.hasDerivAt_resultant_time
    (stencil : FinitePositionalStencil) (sigma time : ℝ) :
    HasDerivAt (fun phase => stencil.resultant sigma phase)
      (stencil.timeDerivative sigma time) time := by
  simpa only [FinitePositionalStencil.resultant,
    FinitePositionalStencil.timeDerivative, Finset.sum_apply] using
      (HasDerivAt.fun_sum fun n (_hn : n ∈ stencil.support) =>
        (hasDerivAt_variableSigmaNativeState_time n sigma time).const_mul
          (stencil.coefficient n : ℂ))

/-- Every finite real seed/bracket stencil satisfies the exact positional
Cauchy--Riemann identity `partial_time R = i partial_sigma R`. -/
theorem FinitePositionalStencil.timeDerivative_eq_I_mul_sigmaDerivative
    (stencil : FinitePositionalStencil) (sigma time : ℝ) :
    stencil.timeDerivative sigma time =
      Complex.I * stencil.sigmaDerivative sigma time := by
  simp only [FinitePositionalStencil.timeDerivative,
    FinitePositionalStencil.sigmaDerivative,
    variableSigmaNativeStateTimeDerivative]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  ring

/-! ## Complex parameter and local isolation -/

/-- The same positional state as an entire function of the single complex
parameter `sigma + i*time`. -/
def variableSigmaNativeStateComplex (n : ℕ+) (parameter : ℂ) : ℂ :=
  Complex.exp (-(parameter * positionalLog n))

/-- Closed complex derivative of one positional state. -/
def variableSigmaNativeStateComplexDerivative
    (n : ℕ+) (parameter : ℂ) : ℂ :=
  -(positionalLog n : ℂ) * variableSigmaNativeStateComplex n parameter

theorem hasStrictDerivAt_variableSigmaNativeStateComplex
    (n : ℕ+) (parameter : ℂ) :
    HasStrictDerivAt (variableSigmaNativeStateComplex n)
      (variableSigmaNativeStateComplexDerivative n parameter) parameter := by
  have hexponent :
      HasStrictDerivAt (fun z : ℂ => -z * (positionalLog n : ℂ))
        (-(positionalLog n : ℂ)) parameter := by
    simpa using (hasStrictDerivAt_id parameter).fun_neg.mul_const
      (positionalLog n : ℂ)
  simpa [variableSigmaNativeStateComplex,
    variableSigmaNativeStateComplexDerivative, mul_comm] using!
      hexponent.cexp

/-- Substitution of `sigma + i*time` recovers the two-real-parameter state
literally. -/
theorem variableSigmaNativeStateComplex_at_real_parameters
    (n : ℕ+) (sigma time : ℝ) :
    variableSigmaNativeStateComplex n
        ((sigma : ℂ) + Complex.I * (time : ℂ)) =
      variableSigmaNativeState n sigma time := by
  apply congrArg Complex.exp
  simp [positionalExponent]
  ring

/-- Entire resultant of a finite real stencil. -/
def FinitePositionalStencil.complexResultant
    (stencil : FinitePositionalStencil) (parameter : ℂ) : ℂ :=
  ∑ n ∈ stencil.support,
    (stencil.coefficient n : ℂ) *
      variableSigmaNativeStateComplex n parameter

/-- Closed complex derivative of the entire finite resultant. -/
def FinitePositionalStencil.complexDerivative
    (stencil : FinitePositionalStencil) (parameter : ℂ) : ℂ :=
  ∑ n ∈ stencil.support,
    (stencil.coefficient n : ℂ) *
      variableSigmaNativeStateComplexDerivative n parameter

theorem FinitePositionalStencil.hasStrictDerivAt_complexResultant
    (stencil : FinitePositionalStencil) (parameter : ℂ) :
    HasStrictDerivAt stencil.complexResultant
      (stencil.complexDerivative parameter) parameter := by
  simpa [FinitePositionalStencil.complexResultant,
    FinitePositionalStencil.complexDerivative] using!
      (HasStrictDerivAt.fun_sum fun n (_hn : n ∈ stencil.support) =>
        (hasStrictDerivAt_variableSigmaNativeStateComplex n parameter).const_mul
          (stencil.coefficient n : ℂ))

theorem FinitePositionalStencil.complexResultant_at_real_parameters
    (stencil : FinitePositionalStencil) (sigma time : ℝ) :
    stencil.complexResultant ((sigma : ℂ) + Complex.I * (time : ℂ)) =
      stencil.resultant sigma time := by
  simp only [FinitePositionalStencil.complexResultant,
    FinitePositionalStencil.resultant,
    variableSigmaNativeStateComplex_at_real_parameters]

theorem FinitePositionalStencil.complexDerivative_at_real_parameters
    (stencil : FinitePositionalStencil) (sigma time : ℝ) :
    stencil.complexDerivative ((sigma : ℂ) + Complex.I * (time : ℂ)) =
      stencil.sigmaDerivative sigma time := by
  simp only [FinitePositionalStencil.complexDerivative,
    FinitePositionalStencil.sigmaDerivative,
    variableSigmaNativeStateComplexDerivative,
    variableSigmaNativeStateSigmaDerivative,
    variableSigmaNativeStateComplex_at_real_parameters]

/-- A nonzero complex derivative makes the finite positional resultant
injective on some neighborhood of the parameter. -/
theorem FinitePositionalStencil.complexResultant_locally_injective
    (stencil : FinitePositionalStencil) (parameter : ℂ)
    (hderiv : stencil.complexDerivative parameter ≠ 0) :
    ∃ U ∈ 𝓝 parameter, U.InjOn stencil.complexResultant := by
  have hleft :=
    (stencil.hasStrictDerivAt_complexResultant parameter).eventually_left_inverse
      hderiv
  rcases Filter.eventually_iff_exists_mem.mp hleft with ⟨U, hU, hleftU⟩
  refine ⟨U, hU, ?_⟩
  intro x hx y hy hxy
  rw [← hleftU x hx, ← hleftU y hy, hxy]

/-- A zero with nonzero complex derivative is the unique zero on some
neighborhood of its parameter. -/
theorem FinitePositionalStencil.complexResultant_zero_isolated
    (stencil : FinitePositionalStencil) (parameter : ℂ)
    (hzero : stencil.complexResultant parameter = 0)
    (hderiv : stencil.complexDerivative parameter ≠ 0) :
    ∃ U ∈ 𝓝 parameter, ∀ z ∈ U,
      stencil.complexResultant z = 0 ↔ z = parameter := by
  obtain ⟨U, hU, hinj⟩ :=
    stencil.complexResultant_locally_injective parameter hderiv
  refine ⟨U, hU, fun z hz => ?_⟩
  constructor
  · intro hz0
    exact hinj hz (mem_of_mem_nhds hU) (hz0.trans hzero.symm)
  · rintro rfl
    exact hzero

/-- Direct real-parameter form: a zero with nonzero sigma derivative becomes
the unique complex-parameter zero on some neighborhood of `sigma + i*time`. -/
theorem FinitePositionalStencil.resultant_zero_isolated_at_real_parameters
    (stencil : FinitePositionalStencil) (sigma time : ℝ)
    (hzero : stencil.resultant sigma time = 0)
    (hderiv : stencil.sigmaDerivative sigma time ≠ 0) :
    ∃ U ∈ 𝓝 ((sigma : ℂ) + Complex.I * (time : ℂ)), ∀ z ∈ U,
      stencil.complexResultant z = 0 ↔
        z = (sigma : ℂ) + Complex.I * (time : ℂ) := by
  apply stencil.complexResultant_zero_isolated
  · simpa only [stencil.complexResultant_at_real_parameters] using hzero
  · simpa only [stencil.complexDerivative_at_real_parameters] using hderiv

/-! ## The transverse Jacobian and its exact quadratic model -/

/-- Real two-coordinate presentation of a complex number. -/
def unpackComplex (z : ℂ) : ℝ × ℝ :=
  (z.re, z.im)

/-- Counterclockwise quarter-turn on the native real plane. -/
def quarterTurn (u : ℝ × ℝ) : ℝ × ℝ :=
  (-u.2, u.1)

/-- Euclidean quadratic energy on the native plane. -/
def planeEnergy (u : ℝ × ℝ) : ℝ :=
  u.1 ^ 2 + u.2 ^ 2

/-- Oriented determinant on the native plane. -/
def planeDet (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

theorem unpackComplex_I_mul (z : ℂ) :
    unpackComplex (Complex.I * z) = quarterTurn (unpackComplex z) := by
  simp [unpackComplex, quarterTurn]

theorem planeDet_self_quarterTurn (u : ℝ × ℝ) :
    planeDet u (quarterTurn u) = planeEnergy u := by
  simp [planeDet, quarterTurn, planeEnergy]
  ring

/-- The determinant of the two positional derivative columns is the squared
Euclidean norm of the sigma derivative. -/
theorem FinitePositionalStencil.jacobianDeterminant_eq_energy
    (stencil : FinitePositionalStencil) (sigma time : ℝ) :
    planeDet (unpackComplex (stencil.sigmaDerivative sigma time))
        (unpackComplex (stencil.timeDerivative sigma time)) =
      planeEnergy (unpackComplex (stencil.sigmaDerivative sigma time)) := by
  rw [stencil.timeDerivative_eq_I_mul_sigmaDerivative,
    unpackComplex_I_mul, planeDet_self_quarterTurn]

theorem planeEnergy_pos_iff (u : ℝ × ℝ) :
    0 < planeEnergy u ↔ u ≠ 0 := by
  rcases u with ⟨x, y⟩
  simp only [planeEnergy, ne_eq]
  constructor
  · intro h hzero
    simp only [Prod.mk_eq_zero] at hzero
    rcases hzero with ⟨rfl, rfl⟩
    norm_num at h
  · intro h
    by_cases hx : x = 0
    · have hy : y ≠ 0 := by
        intro hy
        apply h
        simp [hx, hy]
      nlinarith [sq_pos_of_ne_zero hy]
    · nlinarith [sq_pos_of_ne_zero hx, sq_nonneg y]

/-- A nonzero sigma derivative gives a nonzero, positively oriented Jacobian. -/
theorem FinitePositionalStencil.jacobianDeterminant_pos
    (stencil : FinitePositionalStencil) (sigma time : ℝ)
    (hderiv : stencil.sigmaDerivative sigma time ≠ 0) :
    0 < planeDet (unpackComplex (stencil.sigmaDerivative sigma time))
      (unpackComplex (stencil.timeDerivative sigma time)) := by
  rw [stencil.jacobianDeterminant_eq_energy, planeEnergy_pos_iff]
  intro hzero
  apply hderiv
  apply Complex.ext
  · simpa [unpackComplex] using congrArg Prod.fst hzero
  · simpa [unpackComplex] using congrArg Prod.snd hzero

/-- Exact energy of the first-order transverse model
`a * delta + J a * tau`. -/
theorem linearizedTransverseEnergy
    (a : ℝ × ℝ) (delta tau : ℝ) :
    planeEnergy (delta • a + tau • quarterTurn a) =
      planeEnergy a * (delta ^ 2 + tau ^ 2) := by
  rcases a with ⟨x, y⟩
  simp [planeEnergy, quarterTurn, Prod.smul_mk]
  ring

/-- For a nonzero transverse derivative, varying time cannot lower the
first-order energy below the pure sigma displacement. -/
theorem linearizedTransverseEnergy_minimized_at_zero_timeShift
    {a : ℝ × ℝ} (ha : a ≠ 0) (delta tau : ℝ) :
    planeEnergy a * delta ^ 2 ≤
      planeEnergy (delta • a + tau • quarterTurn a) := by
  rw [linearizedTransverseEnergy]
  have henergy : 0 ≤ planeEnergy a := (planeEnergy_pos_iff a).2 ha |>.le
  nlinarith [sq_nonneg tau]

/-! ## Varying the amplitude-to-energy law -/

/-- General compatibility defect `q*sigma - eta - 1`. -/
def compatibilityDefect (q eta sigma : ℝ) : ℝ :=
  q * sigma - eta - 1

/-- Scalar carry mass supplied by the prior positional-depth layer.  It is
independent of `q`, `eta`, and `sigma`. -/
def carryMassAtDepth (base depth : ℝ) : ℝ :=
  base ^ (-depth)

/-- Variable-power energy with depth weight `base^(eta*depth)`. -/
def weightedPowerEnergy
    (base depth q eta sigma : ℝ) : ℝ :=
  base ^ (eta * depth) * (base ^ (-depth * sigma)) ^ q

/-- Closed exponent form of the weighted power energy. -/
theorem weightedPowerEnergy_eq_closedForm
    {base : ℝ} (hbase : 0 < base) (depth q eta sigma : ℝ) :
    weightedPowerEnergy base depth q eta sigma =
      base ^ (-depth * (q * sigma - eta)) := by
  rw [weightedPowerEnergy, ← Real.rpow_mul hbase.le,
    ← Real.rpow_add hbase]
  congr 1
  ring

/-- At positive depth in a nondegenerate positional base, matching carry mass is
equivalent to the affine compatibility surface `q*sigma - eta = 1`. -/
theorem weightedPowerEnergy_eq_carryMassAtDepth_iff
    {base depth q eta sigma : ℝ} (hbase : 1 < base) (hdepth : 0 < depth) :
    weightedPowerEnergy base depth q eta sigma = carryMassAtDepth base depth ↔
      q * sigma - eta = 1 := by
  rw [weightedPowerEnergy_eq_closedForm (zero_lt_one.trans hbase),
    carryMassAtDepth,
    Real.rpow_right_inj (zero_lt_one.trans hbase) (ne_of_gt hbase)]
  constructor <;> intro h
  · nlinarith
  · nlinarith

theorem compatibilityDefect_eq_zero_iff (q eta sigma : ℝ) :
    compatibilityDefect q eta sigma = 0 ↔ q * sigma - eta = 1 := by
  simp [compatibilityDefect, sub_eq_zero]

/-- Canonical quadratic unweighted compatibility selects exactly one half. -/
theorem canonicalCompatibility_iff (sigma : ℝ) :
    compatibilityDefect 2 0 sigma = 0 ↔ sigma = (1 : ℝ) / 2 := by
  rw [compatibilityDefect_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- With neutral depth weights, changing the positive power selects `1/q`. -/
theorem neutralWeightCompatibility_iff
    {q sigma : ℝ} (hq : q ≠ 0) :
    compatibilityDefect q 0 sigma = 0 ↔ sigma = 1 / q := by
  rw [compatibilityDefect_eq_zero_iff]
  constructor
  · intro h
    apply (eq_div_iff hq).2
    linarith
  · intro h
    rw [h]
    field_simp
    norm_num

/-- With quadratic power, a fixed depth tilt `eta` selects `(1+eta)/2`. -/
theorem quadraticWeightCompatibility_iff (eta sigma : ℝ) :
    compatibilityDefect 2 eta sigma = 0 ↔
      sigma = (1 + eta) / 2 := by
  rw [compatibilityDefect_eq_zero_iff]
  constructor <;> intro h <;> linarith

/-- Choosing the power pointwise as `1/sigma` cancels the defect by
construction. -/
theorem adaptivePowerCompatibility {sigma : ℝ} (hsigma : sigma ≠ 0) :
    compatibilityDefect (1 / sigma) 0 sigma = 0 := by
  rw [compatibilityDefect_eq_zero_iff]
  field_simp
  norm_num

/-- Choosing the depth weight pointwise as `2*sigma-1` cancels the canonical
quadratic defect by construction. -/
theorem adaptiveWeightCompatibility (sigma : ℝ) :
    compatibilityDefect 2 (2 * sigma - 1) sigma = 0 := by
  simp [compatibilityDefect]

/-! ## Changing the readout -/

/-- Power-dual finite readout.  This is a new map when `q` changes. -/
def qDualReadout {ι : Type*}
    (support : Finset ι) (state : ι → ℂ) (q : ℝ) : ℂ :=
  ∑ i ∈ support, (‖state i‖ ^ (q - 2) : ℝ) • state i

/-- At `q=2` the power-dual readout is literally the original linear sum. -/
theorem qDualReadout_two {ι : Type*}
    (support : Finset ι) (state : ι → ℂ) :
    qDualReadout support state 2 = ∑ i ∈ support, state i := by
  simp [qDualReadout]

end

end GreenFrame.VariableNormSigma
