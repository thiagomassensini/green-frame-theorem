import GreenFrame.Concrete.Analysis.TowerTFVDCoordinates
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

/-!
# Molecular TFVD Green metric

The centered interior port at a positive index j has causal synthesis
column (n-j) η^(n-j) for n>j.  This is the one-step delayed version of the
causal tower Green kernel, not the unshifted depth-one stencil.  All Gram
entries below are sums of actual column products.  No material-state
injectivity or all-camera summability is asserted.
-/

open scoped BigOperators

namespace GreenFrame.Concrete.MolecularTFVD

noncomputable section

def firstMoment (x : ℝ) : ℝ := x / (1 - x)^2

def secondMoment (x : ℝ) : ℝ := x * (1 + x) / (1 - x)^3

private theorem momentOne_hasSum (x : ℝ) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * x^(n+1)) (firstMoment x) := by
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hx).mul_left x
  have hv : firstMoment x = x * (1 / (1 - x)^(1+1)) := by
    unfold firstMoment
    norm_num
    ring
  rw [hv]
  apply h.congr_fun
  intro n
  simp [Nat.choose_one_right, pow_succ]
  ring

private theorem momentTwo_hasSum (x : ℝ) (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1)^2 * x^(n+1)) (secondMoment x) := by
  have h := ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hx).mul_left (2*x)).sub
    (momentOne_hasSum x hx)
  have hv : secondMoment x = 2*x*(1/(1-x)^(2+1)) - firstMoment x := by
    unfold firstMoment secondMoment
    have hn : 1 - x ≠ 0 := by
      intro he
      have : x = 1 := by linarith
      simp [this] at hx
    field_simp
    ring
  rw [hv]
  apply h.congr_fun
  intro n
  simp [Nat.cast_choose_two, pow_succ]
  ring

/-- Inner product of the centered Green columns on their common tail,
parametrized by the nonnegative distance d. -/
theorem greenColumnOverlap_hasSum (eta : ℝ) (hη : ‖eta‖ < 1) (d : ℕ) :
    HasSum (fun n : ℕ =>
      ((n+d+1 : ℕ) : ℝ) * eta^(n+d+1) *
      (((n+1 : ℕ) : ℝ) * eta^(n+1)))
      (eta^d * (secondMoment (eta^2) + (d : ℝ) * firstMoment (eta^2))) := by
  have hq : ‖eta^2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg eta]
  have h := ((momentTwo_hasSum (eta^2) hq).add
    ((momentOne_hasSum (eta^2) hq).mul_left (d : ℝ))).mul_left (eta^d)
  apply h.congr_fun
  intro n
  push_cast
  simp [pow_add]
  ring

/-- Transport a geometric molecular observer directly through a centered
Green column, without materializing the synthesized state. -/
theorem greenColumnObserver_hasSum (eta q g : ℝ) (h : ‖eta*q‖ < 1) (j : ℕ) :
    HasSum (fun n : ℕ => ((n+1 : ℕ) : ℝ) * eta^(n+1) *
      (g*q^(j+n+1))) (g*q^j*firstMoment (eta*q)) := by
  have H := (momentOne_hasSum (eta*q) h).mul_left (g*q^j)
  apply H.congr_fun
  intro n
  push_cast
  simp [pow_add, mul_pow]
  ring

/-- The causal second difference at n+2 and the centered port at n+1
differ by exactly one amplitude factor, provided the ratio is nonzero. -/
theorem causal_eq_scaled_centered (eta : ℝ) (h : eta ≠ 0) (a b c : ℝ) :
    c - 2*eta*b + eta^2*a = eta*(eta⁻¹*c - 2*b + eta*a) := by
  field_simp

/-- Projective reweighting preserves readout and preserves the quadratic
energy in the transported diagonal Green metric. -/
theorem projective_molecular_readout_energy (x u : ℝ) (h : 1-x ≠ 0) :
    (x/(1-x))*((1-x)*u) = x*u ∧
      (1/(1-x)^2)*((1-x)*u)^2 = u^2 := by
  constructor <;> field_simp

/-- Actual centered synthesis column, with zero entries on and before its port. -/
def greenColumn (eta : ℝ) (j n : ℕ) : ℝ :=
  if j < n then ((n-j : ℕ) : ℝ) * eta^(n-j) else 0

/-- The entire Gram entry, not just the tail formula, for ordered port indices. -/
theorem greenGram_ordered_hasSum (eta : ℝ) (hη : ‖eta‖ < 1) (j k : ℕ)
    (hjk : j ≤ k) :
    HasSum (fun n => greenColumn eta j n * greenColumn eta k n)
      (eta^(k-j) * (secondMoment (eta^2) + ((k-j : ℕ) : ℝ) * firstMoment (eta^2))) := by
  let f : ℕ → ℝ := fun n => greenColumn eta j n * greenColumn eta k n
  have hshift : HasSum (fun n => f (n+(k+1)))
      (eta^(k-j) * (secondMoment (eta^2) + ((k-j : ℕ) : ℝ) * firstMoment (eta^2))) := by
    apply (greenColumnOverlap_hasSum eta hη (k-j)).congr_fun
    intro n
    have hj : j < n+(k+1) := by omega
    have hk : k < n+(k+1) := by omega
    simp [f, greenColumn, hj, hk, show n+(k+1)-j = n+(k-j)+1 by omega,
      show n+(k+1)-k = n+1 by omega]
  have hz : ∑ n ∈ Finset.range (k+1), f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hk : ¬ k < n := by
      have := Finset.mem_range.mp hn
      omega
    simp [f, greenColumn, hk]
  have hh := (hasSum_nat_add_iff (k+1)).mp hshift
  simpa [hz, f] using hh

/-- Symmetric distance-only Gram of the entire centered Green columns. -/
theorem greenGram_hasSum (eta : ℝ) (hη : ‖eta‖ < 1) (j k : ℕ) :
    HasSum (fun n => greenColumn eta j n * greenColumn eta k n)
      (eta^(max j k - min j k) *
        (secondMoment (eta^2) + ((max j k - min j k : ℕ) : ℝ) * firstMoment (eta^2))) := by
  rcases le_total j k with h | h
  · simpa [max_eq_right h, min_eq_left h] using greenGram_ordered_hasSum eta hη j k h
  · have hs := greenGram_ordered_hasSum eta hη k j h
    simpa [max_eq_left h, min_eq_right h, mul_comm (greenColumn eta j _) _] using hs

/-- Entire Green-column pairing with a geometric observer. -/
theorem greenObserver_hasSum (eta q g : ℝ) (h : ‖eta*q‖ < 1) (j : ℕ) :
    HasSum (fun n => greenColumn eta j n * (g*q^n))
      (g*q^j*firstMoment (eta*q)) := by
  let f : ℕ → ℝ := fun n => greenColumn eta j n * (g*q^n)
  have hshift : HasSum (fun n => f (n+(j+1))) (g*q^j*firstMoment (eta*q)) := by
    apply (greenColumnObserver_hasSum eta q g h j).congr_fun
    intro n
    have hj : j < n+(j+1) := by omega
    unfold f greenColumn
    rw [if_pos hj, show n+(j+1)-j = n+1 by omega,
      show n+(j+1) = j+n+1 by omega]
  have hz : ∑ n ∈ Finset.range (j+1), f n = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    have hj : ¬ j < n := by
      have := Finset.mem_range.mp hn
      omega
    simp [f, greenColumn, hj]
  have hh := (hasSum_nat_add_iff (j+1)).mp hshift
  simpa [hz, f] using hh

/-- The return slope column is the centered Green column of index zero.
It is used as a boundary direction, not as an interior port. -/
theorem greenColumn_zero_eq_slope (eta : ℝ) (n : ℕ) :
    greenColumn eta 0 n = (n : ℝ)*eta^n := by
  cases n with
  | zero => simp [greenColumn]
  | succ n => simp [greenColumn]

/-- Exact interior/return-slope crossing, including its index factor. -/
theorem greenReturnSlope_hasSum (eta : ℝ) (hη : ‖eta‖ < 1) (j : ℕ) :
    HasSum (fun n => greenColumn eta j n * ((n : ℝ)*eta^n))
      (eta^j * (secondMoment (eta^2) + (j : ℝ)*firstMoment (eta^2))) := by
  simpa [greenColumn_zero_eq_slope] using greenGram_hasSum eta hη j 0

/-- Exact interior/return-value crossing. -/
theorem greenReturnValue_hasSum (eta : ℝ) (hη : ‖eta‖ < 1) (j : ℕ) :
    HasSum (fun n => greenColumn eta j n * eta^n)
      (eta^j * firstMoment (eta^2)) := by
  have hh : ‖eta*eta‖ < 1 := by
    rw [norm_mul]
    nlinarith [norm_nonneg eta]
  simpa [pow_two] using greenObserver_hasSum eta eta 1 hh j

/-- Two streaming states for the distance-only Gram. -/
def scan (eta : ℝ) (B : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | n+1 =>
    let p := scan eta B n
    (eta*(p.1+B n), eta*(p.2+p.1+B n))

/-- Both accumulators recover their full triangular history exactly. -/
theorem scan_eq_sums (eta : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    (scan eta B n).1 = ∑ i ∈ Finset.range n, eta^(n-i)*B i ∧
    (scan eta B n).2 =
      ∑ i ∈ Finset.range n, ((n-i : ℕ) : ℝ)*eta^(n-i)*B i := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    obtain ⟨hp, hd⟩ := ih
    constructor
    · simp only [scan, hp, Finset.sum_range_succ]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [show n+1-i=(n-i)+1 by omega, pow_succ]
        ring
      · simp
    · simp only [scan, hp, hd, Finset.sum_range_succ]
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [show n+1-i=(n-i)+1 by omega, Nat.cast_add, pow_succ]
        push_cast
        ring
      · simp

/-- The causal Gram row below the diagonal is evaluated by two scalars. -/
theorem scan_greenGram_row (eta : ℝ) (B : ℕ → ℝ) (n : ℕ) :
    secondMoment (eta^2)*(scan eta B n).1 +
      firstMoment (eta^2)*(scan eta B n).2 =
    ∑ i ∈ Finset.range n, eta^(n-i) *
      (secondMoment (eta^2) + ((n-i : ℕ) : ℝ)*firstMoment (eta^2))*B i := by
  rw [(scan_eq_sums eta B n).1, (scan_eq_sums eta B n).2,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Closed entry of the full Gram. -/
def gramEntry (eta : ℝ) (j k : ℕ) : ℝ :=
  eta^(max j k - min j k) *
    (secondMoment (eta^2) + ((max j k - min j k : ℕ) : ℝ)*firstMoment (eta^2))

/-- Closed Gram symmetry. -/
theorem gramEntry_symm (eta : ℝ) (j k : ℕ) :
    gramEntry eta j k = gramEntry eta k j := by
  simp [gramEntry, max_comm j k, min_comm j k]

/-- A finite stream of ports synthesizes a generally infinite tail. -/
def finiteSynthesis (eta : ℝ) (B : ℕ → ℝ) (N n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, B j * greenColumn eta j n

/-- The direct dense form, used only as a specification. -/
def finiteGramEnergy (eta : ℝ) (B : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, B j * B k * gramEntry eta j k

/-- The full infinite energy of finite Green synthesis is the closed Gram. -/
theorem finiteSynthesis_energy_hasSum (eta : ℝ) (hη : ‖eta‖ < 1) (B : ℕ → ℝ) (N : ℕ) :
    HasSum (fun n => (finiteSynthesis eta B N n)^2) (finiteGramEnergy eta B N) := by
  unfold finiteGramEnergy
  have H : HasSum (fun n => ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N,
      B j * B k * (greenColumn eta j n * greenColumn eta k n))
      (∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, B j * B k * gramEntry eta j k) := by
    apply hasSum_sum
    intro j hj
    apply hasSum_sum
    intro k hk
    exact (greenGram_hasSum eta hη j k).mul_left (B j * B k)
  apply H.congr_fun
  intro n
  rw [finiteSynthesis, pow_two, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- Exact linear-time streaming quadratic form (two history accumulators). -/
def streamEnergy (eta : ℝ) (B : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N,
    (secondMoment (eta^2)*(B j)^2 +
      2*B j*(secondMoment (eta^2)*(scan eta B j).1 +
        firstMoment (eta^2)*(scan eta B j).2))

/-- The stream evaluates the dense form without approximation. -/
theorem streamEnergy_eq_gram (eta : ℝ) (B : ℕ → ℝ) (N : ℕ) :
    streamEnergy eta B N = finiteGramEnergy eta B N := by
  induction N with
  | zero => simp [streamEnergy, finiteGramEnergy]
  | succ N ih =>
    unfold streamEnergy at ih ⊢
    rw [Finset.sum_range_succ, ih]
    unfold finiteGramEnergy
    rw [Finset.sum_range_succ (fun j => ∑ k ∈ Finset.range (N+1),
      B j * B k * gramEntry eta j k) N]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib]
    have hcross :
        (∑ j ∈ Finset.range N, B j * B N * gramEntry eta j N) =
        B N*(secondMoment (eta^2)*(scan eta B N).1 +
        firstMoment (eta^2)*(scan eta B N).2) := by
      rw [scan_greenGram_row, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hle : j ≤ N := Nat.le_of_lt (Finset.mem_range.mp hj)
      simp [gramEntry, max_eq_right hle, min_eq_left hle]
      ring
    have hsym : (∑ k ∈ Finset.range N, B N * B k * gramEntry eta N k) =
        ∑ j ∈ Finset.range N, B j * B N * gramEntry eta j N := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [gramEntry_symm eta N k]
      ring
    rw [hsym, hcross]
    simp [gramEntry]
    ring

/-- The two-state scan gives the actual infinite tail energy, not a truncated
bulk norm.  Index zero can be used for the slope boundary coefficient. -/
theorem finiteSynthesis_energy_stream_hasSum (eta : ℝ) (hη : ‖eta‖ < 1)
    (B : ℕ → ℝ) (N : ℕ) :
    HasSum (fun n => (finiteSynthesis eta B N n)^2) (streamEnergy eta B N) := by
  rw [streamEnergy_eq_gram]
  exact finiteSynthesis_energy_hasSum eta hη B N

/-- Add the value boundary port while retaining its complete crossing term.
The coefficient B 0 is the slope boundary (if N>0); later B j are interior. -/
theorem fullPortEnergy_hasSum (eta : ℝ) (hη : ‖eta‖ < 1) (B : ℕ → ℝ)
    (h : ℝ) (N : ℕ) :
    HasSum (fun n => (finiteSynthesis eta B N n + h*eta^n)^2)
      (streamEnergy eta B N +
        2*h*(∑ j ∈ Finset.range N, B j * (eta^j * firstMoment (eta^2))) +
        h^2/(1-eta^2)) := by
  have hq : ‖eta^2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg eta]
  have Hcross : HasSum (fun n => ∑ j ∈ Finset.range N,
      B j * (greenColumn eta j n * eta^n))
      (∑ j ∈ Finset.range N, B j * (eta^j * firstMoment (eta^2))) := by
    apply hasSum_sum
    intro j hj
    exact (greenReturnValue_hasSum eta hη j).mul_left (B j)
  have Hreturn := (hasSum_geometric_of_norm_lt_one hq).mul_left (h^2)
  have Hreturn' : HasSum (fun n : ℕ => h^2*(eta^2)^n) (h^2/(1-eta^2)) := by
    simpa [div_eq_mul_inv] using Hreturn
  have HH := ((finiteSynthesis_energy_stream_hasSum eta hη B N).add
      (Hcross.mul_left (2*h))).add Hreturn'
  apply HH.congr_fun
  intro n
  have he : (∑ j ∈ Finset.range N, B j * (greenColumn eta j n * eta^n)) =
      finiteSynthesis eta B N n * eta^n := by
    rw [finiteSynthesis, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  rw [pow_two eta, mul_pow]
  ring

/-- Exact observer readout of the synthesized infinite state from finite ports,
including the value return and the slope at index zero. -/
theorem fullPortReadout_hasSum (eta q g h : ℝ) (hLambda : ‖eta*q‖ < 1)
    (B : ℕ → ℝ) (N : ℕ) :
    HasSum (fun n => (finiteSynthesis eta B N n + h*eta^n)*(g*q^n))
      ((∑ j ∈ Finset.range N, B j*(g*q^j*firstMoment (eta*q))) +
        h*g/(1-eta*q)) := by
  have HH : HasSum (fun n => ∑ j ∈ Finset.range N,
      B j*(greenColumn eta j n * (g*q^n)))
      (∑ j ∈ Finset.range N, B j*(g*q^j*firstMoment (eta*q))) := by
    apply hasSum_sum
    intro j hj
    exact (greenObserver_hasSum eta q g hLambda j).mul_left (B j)
  have HR := (hasSum_geometric_of_norm_lt_one hLambda).mul_left (h*g)
  have HR' : HasSum (fun n : ℕ => h*g*(eta*q)^n) (h*g/(1-eta*q)) := by
    simpa [div_eq_mul_inv] using HR
  apply (HH.add HR').congr_fun
  intro n
  have he : (∑ j ∈ Finset.range N, B j*(greenColumn eta j n * (g*q^n))) =
      finiteSynthesis eta B N n * (g*q^n) := by
    rw [finiteSynthesis, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he, mul_pow]
  ring

/-- The ratio from the native camera lies in the summable Green domain. -/
theorem nativeCarryRatio_norm_lt_one (code : ℕ) : ‖carryRatio code‖ < 1 := by
  have hb : 1 < baseReal code := by
    simp [baseReal, baseNat]
    have hc : 0 ≤ (code : ℝ) := by positivity
    linarith
  have hp := carryRatio_pos code
  have hs : carryRatio code^2 < 1 := by
    rw [carryRatio_sq]
    exact inv_lt_one_of_one_lt₀ hb
  rw [Real.norm_eq_abs, abs_of_pos hp]
  nlinarith

/-- A molecular radius divided by the material center has the squared
native amplitude ratio along the actual positional tower. -/
theorem molecularObserver_eq_nativeRatio (code n : ℕ) (c radius : ℝ) :
    radius/(c*(baseReal code)^n) = (radius/c)*(carryRatio code^2)^n := by
  rw [carryRatio_sq]
  simp [div_eq_mul_inv, mul_inv_rev, inv_pow, mul_assoc, mul_comm]

/-- Native specialization of the complete energy theorem for each camera. -/
theorem nativeFullPortEnergy_hasSum (code : ℕ) (B : ℕ → ℝ) (h : ℝ) (N : ℕ) :
    HasSum (fun n => (finiteSynthesis (carryRatio code) B N n + h*(carryRatio code)^n)^2)
      (streamEnergy (carryRatio code) B N +
        2*h*(∑ j ∈ Finset.range N, B j *
          ((carryRatio code)^j * firstMoment ((carryRatio code)^2))) +
        h^2/(1-(carryRatio code)^2)) :=
  fullPortEnergy_hasSum _ (nativeCarryRatio_norm_lt_one code) B h N

/-- Native observer pairing uses the cube of the native amplitude ratio,
not its square, as the joint Green/geometric readout parameter. -/
theorem nativeFullPortReadout_hasSum (code : ℕ) (B : ℕ → ℝ) (g h : ℝ) (N : ℕ) :
    HasSum (fun n => (finiteSynthesis (carryRatio code) B N n + h*(carryRatio code)^n) *
      (g*((carryRatio code)^2)^n))
      ((∑ j ∈ Finset.range N, B j*(g*((carryRatio code)^2)^j *
        firstMoment ((carryRatio code)^3))) + h*g/(1-(carryRatio code)^3)) := by
  have hLambda : ‖carryRatio code * (carryRatio code)^2‖ < 1 := by
    rw [← pow_succ', norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (nativeCarryRatio_norm_lt_one code) (by decide)
  have HH := fullPortReadout_hasSum (carryRatio code) ((carryRatio code)^2) g h hLambda B N
  simpa only [← pow_succ'] using HH

/-- Exact native chart link in complex quadratures: the normalized tower
causal stencil at a depth of at least two equals η times the centered port
at its parent. The depth-one convention is deliberately not overwritten. -/
theorem nativeTowerTFVD_eq_scaledCentered (t : TowerEvent) (ht : 2 ≤ t.depth) (f : State) :
    normalizedTowerTFVD t f =
      (carryRatio t.code : ℂ) *
        ((carryRatio t.code : ℂ)⁻¹*f t.current - 2*f t.parent +
          (carryRatio t.code : ℂ)*f t.grandparent) := by
  rw [normalizedTowerTFVD_depth_ge_two t ht]
  have hne : (carryRatio t.code : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (carryRatio_pos t.code)
  push_cast
  field_simp

/-- Complex-port energy follows by applying the real theorem to its two
quadratures; this theorem records the local projective transport directly. -/
theorem projective_molecular_complex_energy (x : ℝ) (u : ℂ) (h : 1-x ≠ 0) :
    Complex.ofReal (x/(1-x))*(Complex.ofReal (1-x)*u) = Complex.ofReal x*u ∧
      (1/(1-x)^2)*‖Complex.ofReal (1-x)*u‖^2 = ‖u‖^2 := by
  constructor
  · rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 1
    field_simp
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp

/-- Executable algebraic scan specification retaining both history states and
the running energy in a single recursion. No prefix is scanned twice. -/
def energyScan (eta : ℝ) (B : ℕ → ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => (0, 0, 0)
  | n+1 =>
    let p := energyScan eta B n
    let z := B n
    (eta*(p.1+z), eta*(p.2.1+p.1+z),
      p.2.2 + secondMoment (eta^2)*z^2 +
        2*z*(secondMoment (eta^2)*p.1 + firstMoment (eta^2)*p.2.1))

/-- The single-pass recurrence computes the two exact histories and energy. -/
theorem energyScan_eq (eta : ℝ) (B : ℕ → ℝ) (N : ℕ) :
    (energyScan eta B N).1 = (scan eta B N).1 ∧
    (energyScan eta B N).2.1 = (scan eta B N).2 ∧
    (energyScan eta B N).2.2 = streamEnergy eta B N := by
  induction N with
  | zero => simp [energyScan, scan, streamEnergy]
  | succ N ih =>
    obtain ⟨h1,h2,h3⟩ := ih
    constructor
    · simp [energyScan, scan, h1]
    constructor
    · simp [energyScan, scan, h1, h2]
    · simp only [energyScan, h1, h2, h3, streamEnergy, Finset.sum_range_succ]
      ring

/-- The actual one-pass running energy gives the infinite norm of the
centered synthesis, rather than the norm of a finite prefix. -/
theorem energyScan_synthesis_hasSum (eta : ℝ) (hη : ‖eta‖ < 1) (B : ℕ → ℝ) (N : ℕ) :
    HasSum (fun n => (finiteSynthesis eta B N n)^2) ((energyScan eta B N).2.2) := by
  rw [(energyScan_eq eta B N).2.2]
  exact finiteSynthesis_energy_stream_hasSum eta hη B N

/-- A centered Green column solves the causal normalized second difference
with a single impulse shifted by one index and scaled by η. -/
theorem greenColumn_causal_impulse (eta : ℝ) (j n : ℕ) :
    greenColumn eta j (n+2) - 2*eta*greenColumn eta j (n+1) +
      eta^2*greenColumn eta j n = if j=n+1 then eta else 0 := by
  by_cases h : j < n
  · have h1 : j < n+1 := by omega
    have h2 : j < n+2 := by omega
    have hn : j ≠ n+1 := by omega
    simp only [greenColumn, if_pos h, if_pos h1, if_pos h2, if_neg hn,
      show n+2-j=(n-j)+2 by omega, show n+1-j=(n-j)+1 by omega,
      Nat.cast_add, pow_add]
    push_cast
    ring
  · by_cases he : j = n
    · subst j
      simp [greenColumn, show n+2-n=2 by omega, show n+1-n=1 by omega]
      ring
    · by_cases he' : j=n+1
      · subst j
        simp [greenColumn, show n+2-(n+1)=1 by omega]
      · have h1 : ¬ j < n+1 := by omega
        have h2 : ¬ j < n+2 := by omega
        simp [greenColumn, h, h1, h2, he']

/-- The value return is annihilated by the causal normalized difference. -/
theorem valueReturn_causal_zero (eta : ℝ) (n : ℕ) :
    eta^(n+2) - 2*eta*eta^(n+1) + eta^2*eta^n = 0 := by
  rw [pow_add eta n 2, pow_succ]
  ring

/-- Running geometric observer weight and accumulated weighted port readout. -/
def observerScan (q g : ℝ) (B : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (g, 0)
  | n+1 =>
    let p := observerScan q g B n
    (q*p.1, p.2+B n*p.1)

/-- No power table or synthesized bulk is needed for a geometric readout. -/
theorem observerScan_eq (q g : ℝ) (B : ℕ → ℝ) (N : ℕ) :
    (observerScan q g B N).1 = g*q^N ∧
    (observerScan q g B N).2 = ∑ j ∈ Finset.range N, B j*(g*q^j) := by
  induction N with
  | zero => simp [observerScan]
  | succ N ih =>
    obtain ⟨h1,h2⟩ := ih
    constructor
    · simp [observerScan, h1, pow_succ]
      ring
    · simp [observerScan, h1, h2, Finset.sum_range_succ]

/-- Complete energy, including the value-port crossing, via constant-size
recurrences. B 0 represents slope and B j with j>0 the interior ports. -/
def fullEnergyScan (eta : ℝ) (B : ℕ → ℝ) (h : ℝ) (N : ℕ) : ℝ :=
  (energyScan eta B N).2.2 +
    2*h*firstMoment (eta^2)*(observerScan eta 1 B N).2 +
    h^2/(1-eta^2)

/-- Complete infinite energy computed by the actual running scans. -/
theorem fullEnergyScan_hasSum (eta : ℝ) (hη : ‖eta‖ < 1)
    (B : ℕ → ℝ) (h : ℝ) (N : ℕ) :
    HasSum (fun n => (finiteSynthesis eta B N n + h*eta^n)^2)
      (fullEnergyScan eta B h N) := by
  unfold fullEnergyScan
  rw [(energyScan_eq eta B N).2.2, (observerScan_eq eta 1 B N).2]
  have he : firstMoment (eta^2)*(∑ j ∈ Finset.range N, B j*(1*eta^j)) =
      ∑ j ∈ Finset.range N, B j*(eta^j*firstMoment (eta^2)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [one_mul]
    ring
  rw [mul_assoc (2*h), he]
  exact fullPortEnergy_hasSum eta hη B h N

/-- Complete readout of the infinite synthesis from the geometric scan. -/
theorem fullReadoutScan_hasSum (eta q g h : ℝ) (hLambda : ‖eta*q‖ < 1)
    (B : ℕ → ℝ) (N : ℕ) :
    HasSum (fun n => (finiteSynthesis eta B N n + h*eta^n)*(g*q^n))
      (firstMoment (eta*q)*(observerScan q g B N).2 + h*g/(1-eta*q)) := by
  rw [(observerScan_eq q g B N).2, Finset.mul_sum]
  have he : (∑ j ∈ Finset.range N, firstMoment (eta*q)*(B j*(g*q^j))) =
      ∑ j ∈ Finset.range N, B j*(g*q^j*firstMoment (eta*q)) := by
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [he]
  exact fullPortReadout_hasSum eta q g h hLambda B N

/-- Two real synthesis channels package losslessly into complex material
coordinates; the sum of the two scans is the complex quadratic energy. -/
def complexPortSynthesis (eta : ℝ) (B : ℕ → ℂ) (h : ℂ) (N n : ℕ) : ℂ :=
  ⟨finiteSynthesis eta (fun j => (B j).re) N n + h.re*eta^n,
   finiteSynthesis eta (fun j => (B j).im) N n + h.im*eta^n⟩

/-- The energy certificate preserves both quadratures, not merely a scalar
readout. It covers all finite-support complex ports and the full infinite tail. -/
theorem complexFullEnergyScan_hasSum (eta : ℝ) (hη : ‖eta‖ < 1)
    (B : ℕ → ℂ) (h : ℂ) (N : ℕ) :
    HasSum (fun n => ‖complexPortSynthesis eta B h N n‖^2)
      (fullEnergyScan eta (fun j => (B j).re) h.re N +
        fullEnergyScan eta (fun j => (B j).im) h.im N) := by
  apply ((fullEnergyScan_hasSum eta hη (fun j => (B j).re) h.re N).add
    (fullEnergyScan_hasSum eta hη (fun j => (B j).im) h.im N)).congr_fun
  intro n
  rw [Complex.sq_norm, complexPortSynthesis, Complex.normSq_mk]
  ring

end
end GreenFrame.Concrete.MolecularTFVD
