module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Formal.Lean.WinterScores
public import Formal.Lean.WinterContact
public import Formal.Lean.WinterWedge
public import Formal.Lean.WinterGaussian
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-!
Generic comparison with column-wise and row-wise hypotheses kept explicit.
A Curve stores the score laws and the integration-by-parts data, not a
concavity, supporting-plane or equilibrium conclusion.
-/
open MeasureTheory Filter Set Topology WinterContact WinterWedge
noncomputable section
namespace WinterSupport
variable {V E N Ω : Type} [Fintype V] [Fintype E] [Fintype N] [MeasurableSpace Ω]

/-- At each interior interpolation parameter. -/
structure Second (V Ω : Type) [Fintype V] [MeasurableSpace Ω] (d : ℝ) where
  τ : ℝ
  l : ℝ
  μ : Measure Ω
  f2 : ℝ
  T : Ω → Matrix V V ℝ
  hτ : 0 < τ
  hl : 0 ≤ l
  symm : ∀ x i j, T x i j = T x j i
  integ : Integrable (fun x => Matrix.trace (T x * T x)) μ
  approx : WinterGaussian.Approximation μ l f2 T
  identity : τ^3*d = f2 - (∫ x, Matrix.trace (T x * T x) ∂μ)/2

theorem second_nonpos {d : ℝ} (S : Second V Ω d) : d ≤ 0 :=
  WinterGaussian.nonpositive_curvature S.hτ S.hl S.T S.symm S.integ S.approx S.identity

/-- Scalar integration from the second derivative to a one-sided support. -/
theorem curve_bound (f : ℝ → ℝ)
    (smooth : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ f x)
    (smooth' : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (deriv f) x)
    (data : ∀ x ∈ Ioo (0:ℝ) 1, Second V Ω (deriv (deriv f) x)) :
    f 1 - f 0 ≤ deriv f 0 := by
  have HC : ConcaveOn ℝ (Icc (0:ℝ) 1) f := by
    apply concaveOn_of_deriv2_nonpos (convex_Icc 0 1)
    · exact fun x hx => (smooth x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (smooth x (interior_subset hx)).differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => (smooth' x hx).differentiableWithinAt
    · rw [interior_Icc]
      exact fun x hx => second_nonpos (data x hx)
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  simpa [slope_def_field] using HC.slope_le_deriv h0 h1 zero_lt_one (smooth 0 h0)

/-- E indexes edges, N indexes all other unordered pairs. -/
structure Row (V Ω : Type) [MeasurableSpace Ω] (target : ℝ) where
  law : Law V Ω
  density : ℝ
  meas : ∀ n, AEStronglyMeasurable (law.factor n) law.μ
  wedge : density * (∫ x, law.win x ∂law.μ) = target

def coeff {t : ℝ} (d : Row V Ω t) (n : ℕ) := d.density * d.law.mass n

omit [Fintype V] in
theorem coeff_limit {t : ℝ} (d : Row V Ω t) : Tendsto (coeff d) atTop (𝓝 t) := by
  have h := (d.law.mass_limit d.meas).const_mul d.density
  rw [d.wedge] at h
  exact h

omit [Fintype V] in
theorem finite_limit {I : Type} [Fintype I] (w z : I → ℝ) (rows : ∀ e, Row V Ω (w e)) :
    Tendsto (fun n => ∑ e, coeff (rows e) n * z e) atTop (𝓝 (∑ e, w e * z e)) :=
  tendsto_finsetSum Finset.univ fun e _ => (coeff_limit (rows e)).mul_const (z e)

abbrev Points (V : Type) := Pos V (Fin 3)

structure Start (V E N Ω : Type) [Fintype V] [Fintype E] [Fintype N] [MeasurableSpace Ω]
    (l r : E → V) (P : Points V) (w : E → ℝ) (B : Points V) (α : V → ℝ) where
  edge : ∀ e, Row V Ω (w e)
  other : N → Row V Ω 0
  mass : WinterScores.Mass V Ω α

  f : Points V → ℕ → ℝ → ℝ
  initial : ∀ X, ∃ C : ℝ, ∀ n, |f X n 0 - pairing B P| ≤ C / rate n
  smooth : ∀ X n x, x ∈ Icc (0:ℝ) 1 → DifferentiableAt ℝ (f X n) x
  smooth' : ∀ X n x, x ∈ Ioo (0:ℝ) 1 → DifferentiableAt ℝ (deriv (f X n)) x
  second : ∀ X n x, x ∈ Ioo (0:ℝ) 1 → Second V Ω (deriv (deriv (f X n)) x)
  gaps : Points V → N → ℝ
  first : ∀ X n, deriv (f X n) 0 =
     ((∑ e, coeff (edge e) n * (lengthSq l r X e - lengthSq l r P e)) +
      ∑ j, coeff (other j) n * gaps X j) / 2

variable {l r : E → V} {P Q B B' : Points V} {w w' : E → ℝ} {α : V → ℝ}
namespace Start
variable (S : Start V E N Ω l r P w B α)

/-- The retained winner at the second endpoint. Only pointwise boundedness
of the optimizing shifts in n is needed, not their convergence. -/
def Retains (B₁ : Points V) : Prop :=
  ∀ X, ∃ (C : ℝ) (b : ℕ → V → ℝ), (∀ n v, |b n v| ≤ C) ∧
   ∀ n, Nonempty (WinterScores.Score V Ω B₁ X α (S.mass.seq n) (b n) (S.f X n 1))

theorem deriv_limit (X : Points V) :
    Tendsto (fun n => deriv (S.f X n) 0) atTop
      (𝓝 ((energy l r w X - energy l r w P) / 2)) := by
  have h := ((finite_limit w (fun e => lengthSq l r X e - lengthSq l r P e) S.edge).add
      (finite_limit (fun _ => 0) (S.gaps X) S.other)).div_const 2
  simp only [S.first]
  simpa only [zero_mul,Finset.sum_const_zero,add_zero, mul_sub,Finset.sum_sub_distrib,energy] using h

theorem support (B₁ : Points V) (ret : S.Retains B₁) (X : Points V) :
    pairing B₁ X ≤ pairing B P + (energy l r w X - energy l r w P) / 2 := by
  obtain ⟨C,b,hb,hret⟩ := ret X
  have error : Tendsto (fun n => ∑ v, |S.mass.seq n v - α v| * C) atTop (𝓝 0) := by
    have hv (v : V) : Tendsto (fun n => |S.mass.seq n v - α v| * C) atTop (𝓝 0) := by
      simpa using (((S.mass.limit v).sub_const (α v)).abs.mul_const C)
    simpa using tendsto_finsetSum (s := Finset.univ) (fun v _ => hv v)
  have step (n : ℕ) : pairing B₁ X ≤
      S.f X n 0 + deriv (S.f X n) 0 + ∑ v, |S.mass.seq n v - α v| * C := by
    have sup := curve_bound _ (S.smooth X n) (S.smooth' X n) (S.second X n)
    obtain ⟨obj⟩ := hret n
    refine obj.bound.trans (add_le_add (by linarith) ?_)
    apply Finset.sum_le_sum
    intro v _
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hb n v) (abs_nonneg _)
  obtain ⟨D,hD⟩ := S.initial X
  have t := WinterScores.start_limit _ _ D hD
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds
    ((t.add (S.deriv_limit X)).add error) (Filter.Eventually.of_forall step)
  simpa only [add_zero] using h
end Start
#print axioms second_nonpos
#print axioms curve_bound
#print axioms coeff_limit
#print axioms finite_limit
#print axioms Start.deriv_limit
#print axioms Start.support
end WinterSupport
