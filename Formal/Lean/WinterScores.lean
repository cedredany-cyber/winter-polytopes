module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Formal.Lean.WinterWedge
public import Formal.Lean.WinterContact

@[expose] public section
open MeasureTheory Filter Topology WinterWedge WinterContact
noncomputable section

namespace WinterWedge.Law
variable {V Ω : Type} [MeasurableSpace Ω] (L : Law V Ω)

def share (n : ℕ) (x : Ω) : ℝ := (1 + L.rest n x)⁻¹

theorem share_limit (meas : ∀ n, AEStronglyMeasurable (L.share n) L.μ) :
    Tendsto (fun n => ∫ x, L.share n x ∂L.μ) atTop (𝓝 (∫ x, L.win x ∂L.μ)) := by
  let _ : IsFiniteMeasure L.μ := L.finite
  apply tendsto_integral_of_dominated_convergence (fun _ => 1) meas (integrable_const 1)
  · intro n
    filter_upwards with x
    have h : 1 ≤ 1 + L.rest n x := le_add_of_nonneg_right (L.rest_nonneg n x)
    unfold share
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ h
  · filter_upwards [L.dichotomy] with x hx
    rcases hx with ⟨h,hw⟩ | ⟨h,hw⟩
    · simpa [share,hw] using ((L.rest_small x h).const_add (1:ℝ)).inv₀ (by simp)
    · simpa [share,hw,Function.comp_def] using tendsto_inv_atTop_zero.comp (L.denom_large x h)
end WinterWedge.Law

namespace WinterScores
variable {V Ω : Type} [Fintype V] [MeasurableSpace Ω]
abbrev XYZ (V : Type) := Pos V (Fin 3)

/-- One winning-cone law per label. -/
structure Mass (V Ω : Type) [MeasurableSpace Ω] (α : V → ℝ) where
  law : V → Law V Ω
  meas : ∀ i n, AEStronglyMeasurable ((law i).share n) (law i).μ
  area : ∀ i, (∫ x, (law i).win x ∂(law i).μ) = α i

variable {α : V → ℝ}
def Mass.seq (m : Mass V Ω α) (n : ℕ) (i : V) :=
  ∫ x, (m.law i).share n x ∂(m.law i).μ

omit [Fintype V] in
theorem Mass.limit (m : Mass V Ω α) (i : V) :
    Tendsto (fun n => m.seq n i) atTop (𝓝 (α i)) := by
  have h := (m.law i).share_limit (m.meas i)
  rw [m.area] at h
  exact h

theorem start_limit (f : ℕ → ℝ) (s C : ℝ) (h : ∀ n, |f n - s| ≤ C / rate n) :
    Tendsto f atTop (𝓝 s) := by
  have he : Tendsto (fun n => C / rate n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp rate_top).const_mul C
  have lower := tendsto_const_nhds (x := s) (f := (atTop : Filter ℕ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (by simpa using lower.sub he : Tendsto (fun n => s - C / rate n) atTop (𝓝 s))
    (by simpa using lower.add he : Tendsto (fun n => s + C / rate n) atTop (𝓝 s)) ?_ ?_
  · intro n
    have hn := (abs_le.mp (h n)).1
    dsimp
    linarith
  · intro n
    have hn := (abs_le.mp (h n)).2
    dsimp
    linarith

/-- Terminal expected cost evaluated at a minimizing shift. The input
retains a pointwise score, rather than a bound on the optimized value.
Its pairing is encoded by the first moment of every winning cone. -/
structure Score (V Ω : Type) [Fintype V] [MeasurableSpace Ω]
    (B X : XYZ V) (α a b : V → ℝ) (value : ℝ) where
  μ : Measure Ω
  smooth : Ω → ℝ
  pick : V → Ω → ℝ
  mass : V → Ω → ℝ
  error : Ω → ℝ
  actual : value = (∫ x, smooth x ∂μ) - ∑ i, a i * b i
  sm : Integrable smooth μ
  ip : ∀ i, Integrable (pick i) μ
  im : ∀ i, Integrable (mass i) μ
  ie : Integrable error μ
  hp : ∀ i, (∫ x, pick i x ∂μ) = ∑ k, B i k * X i k
  hm : ∀ i, (∫ x, mass i x ∂μ) = α i
  centering : (∫ x, error x ∂μ) = 0
  retain : ∀ᵐ x ∂μ, (∑ i, (pick i x + mass i x * b i)) + error x ≤ smooth x

theorem Score.bound {B X : XYZ V} {a b : V → ℝ} {value : ℝ} (s : Score V Ω B X α a b value) :
    pairing B X ≤ value + ∑ i, (a i - α i) * b i := by
  have hh (i : V) : Integrable (fun x => s.pick i x + s.mass i x * b i) s.μ :=
    (s.ip i).add ((s.im i).mul_const (b i))
  have hs := integrable_finsetSum Finset.univ (fun i _ => hh i)
  have he := integral_mono_ae (hs.add s.ie) s.sm s.retain
  simp only [Pi.add_apply, integral_add hs s.ie, s.centering, add_zero,
     integral_finsetSum Finset.univ (fun i _ => hh i)] at he
  have eq (i : V) : (∫ x, s.pick i x + s.mass i x * b i ∂s.μ) =
      (∑ k, B i k * X i k) + α i * b i := by
    rw [integral_add (s.ip i) ((s.im i).mul_const (b i)), integral_mul_const, s.hp, s.hm]
  simp only [eq, Finset.sum_add_distrib] at he
  simp only [s.actual,pairing,sub_mul,Finset.sum_sub_distrib]
  linarith

#print axioms WinterWedge.Law.share_limit
#print axioms Mass.limit
#print axioms start_limit
#print axioms Score.bound
end WinterScores
