module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Limit at a singular initial covariance. The product measure includes
a logistic coordinate.  This absorbs the otherwise unbounded domain of
integration without truncation. No independence axiom is needed for the
limit itself. Derivation of the disintegration and normal cone masses
from a convex polyhedron is a separate geometric input.
-/
open MeasureTheory Filter Topology
noncomputable section
namespace WinterWedge

def rate (n : ℕ) : ℝ := (n : ℝ) + 1

theorem rate_top : Tendsto rate atTop atTop :=
  tendsto_atTop_mono (fun n => show (n : ℝ) ≤ rate n from le_add_of_nonneg_right zero_le_one)
    tendsto_natCast_atTop_atTop

variable {V Ω : Type} [MeasurableSpace Ω]

/-- At fixed transverse and logistic coordinates, competing scores have
the form rate n * a(k) + b(k). The tied pair is omitted from K. -/
structure Law (V Ω : Type) [MeasurableSpace Ω] where
  K : Finset V
  μ : Measure Ω
  finite : IsFiniteMeasure μ
  a : V → Ω → ℝ
  b : V → Ω → ℝ
  u : Ω → ℝ
  win : Ω → ℝ
  dichotomy : ∀ᵐ x ∂μ, ((∀ k ∈ K, a k x < 0) ∧ win x = 1) ∨
    ((∃ k ∈ K, 0 < a k x) ∧ win x = 0)

namespace Law
variable (L : Law V Ω)

def rest (n : ℕ) (x : Ω) : ℝ :=
  ∑ k ∈ L.K, Real.exp (L.a k x * rate n) * Real.exp (L.b k x)

def factor (n : ℕ) (x : Ω) : ℝ :=
  Real.exp (-((L.u x / rate n)^2) / 2) * ((1 + L.rest n x)⁻¹)^2

theorem rest_nonneg (n : ℕ) (x : Ω) : 0 ≤ L.rest n x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

theorem factor_bound (n : ℕ) (x : Ω) : ‖L.factor n x‖ ≤ 1 := by
  have hd : 1 ≤ 1 + L.rest n x := le_add_of_nonneg_right (L.rest_nonneg n x)
  have he : Real.exp (-((L.u x / rate n)^2) / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith [sq_nonneg (L.u x / rate n)]
  have hi : 0 ≤ (1 + L.rest n x)⁻¹ := inv_nonneg.mpr (by linarith)
  have hj : (1 + L.rest n x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd
  unfold factor
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans (by rw [one_mul]; nlinarith)

theorem rest_small (x : Ω) (h : ∀ k ∈ L.K, L.a k x < 0) :
    Tendsto (fun n => L.rest n x) atTop (𝓝 0) := by
  have aux (k : V) (hk : k ∈ L.K) :
      Tendsto (fun n => Real.exp (L.a k x * rate n) * Real.exp (L.b k x)) atTop (𝓝 0) := by
    have hc := (Real.tendsto_exp_atBot.comp (rate_top.const_mul_atTop_of_neg (h k hk))).mul_const
      (Real.exp (L.b k x))
    simpa [Function.comp_def] using hc
  simpa [rest] using tendsto_finsetSum L.K aux

theorem denom_large (x : Ω) (h : ∃ k ∈ L.K, 0 < L.a k x) :
    Tendsto (fun n => 1 + L.rest n x) atTop atTop := by
  obtain ⟨k,hk,hp⟩ := h
  have ht := (Real.tendsto_exp_atTop.comp (rate_top.const_mul_atTop hp)).atTop_mul_const
      (Real.exp_pos (L.b k x))
  refine tendsto_atTop_mono (fun n => ?_) ht
  apply le_add_of_nonneg_of_le zero_le_one
  exact Finset.single_le_sum (f := fun i => Real.exp (L.a i x * rate n) * Real.exp (L.b i x))
    (fun i _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hk

theorem factor_tendsto :
    ∀ᵐ x ∂L.μ, Tendsto (fun n => L.factor n x) atTop (𝓝 (L.win x)) := by
  filter_upwards [L.dichotomy] with x hx
  have hd : Tendsto (fun n => L.u x / rate n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp rate_top).const_mul (L.u x)
  have he : Tendsto (fun n => Real.exp (-((L.u x / rate n)^2)/2)) atTop (𝓝 1) := by
    simpa using (((hd.pow 2).neg).div_const 2).rexp
  rcases hx with ⟨h,hw⟩ | ⟨h,hw⟩
  · have hc := ((L.rest_small x h).const_add (1:ℝ)).inv₀ (by simp)
    simpa [factor,hw] using he.mul (hc.pow 2)
  · have hc := tendsto_inv_atTop_zero.comp (L.denom_large x h)
    simpa [factor,hw,Function.comp_def] using he.mul (hc.pow 2)

def mass (n : ℕ) : ℝ := ∫ x, L.factor n x ∂L.μ

theorem mass_limit (meas : ∀ n, AEStronglyMeasurable (L.factor n) L.μ) :
    Tendsto L.mass atTop (𝓝 (∫ x, L.win x ∂L.μ)) := by
  let _ : IsFiniteMeasure L.μ := L.finite
  exact tendsto_integral_of_dominated_convergence (fun _ => 1) meas (integrable_const 1)
    (fun n => Filter.Eventually.of_forall (L.factor_bound n)) L.factor_tendsto
end Law
#print axioms Law.factor_bound
#print axioms Law.rest_small
#print axioms Law.denom_large
#print axioms Law.factor_tendsto
#print axioms Law.mass_limit
end WinterWedge
