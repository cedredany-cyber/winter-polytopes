module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Formal.Lean.WinterFaces

@[expose] public section

/-!
Arbitrary dimension. The interface Poincaré inequality and the
construction of local tests from actual cells remain explicit inputs.
The finite positivity calculation, polarization, the entire induction
on face dimensions, strictness and the endpoint comparison are proved.
-/
open Set WinterFaces
noncomputable section
namespace WinterStrict
set_option maxHeartbeats 850000
variable {V F W E : Type} [AddCommGroup W] [Module ℝ W] [Fintype E]

/-- At one interior parameter. E is the set of interfaces of positive mass.
Faces may be restricted to a full-dimensional cell and its subfaces. -/
structure Slice (V F W E : Type) [AddCommGroup W] [Module ℝ W] [Fintype E]
    (d₀ d₁ : V → V → ℝ) (dd : ℝ) where
  B : Form W
  A : Family F W
  r : V → W
  span : ∀ i j, r i - r j ∈ A.plane A.top
  rate : ∀ i j, B (r i-r j) (r i-r j) = d₁ i j - d₀ i j
  a : E → V
  b : E → V
  coeff : E → ℝ
  pos : ∀ e, 0 < coeff e
  tangential : ℝ
  jump : ℝ
  poincare : jump ≤ tangential
  variation : dd = jump - tangential -
    ∑ e, coeff e * (d₁ (a e) (b e) - d₀ (a e) (b e))^2
  small : ∀ f, A.dim f < 2 →
    A.plane f = ⊥ ∨ ∃ e, A.plane f = Submodule.span ℝ ({r (a e)-r (b e)} : Set W)
  tests : (∀ e, d₁ (a e) (b e) = d₀ (a e) (b e)) →
    ∀ f, A.dim f = 2 → ∃ p : Polygon B (A.plane f), p.gap = tangential - jump

variable {d₀ d₁ : V → V → ℝ} {dd : ℝ}
theorem slice_result (u : Slice V F W E d₀ d₁ dd) : dd ≤ 0 ∧ (dd = 0 → d₀ = d₁) := by
  let c (e : E) := u.coeff e * (d₁ (u.a e) (u.b e) - d₀ (u.a e) (u.b e))^2
  have pos (i : E) (_hi : i ∈ Finset.univ) : 0 ≤ c i :=
    mul_nonneg (u.pos i).le (sq_nonneg _)
  have ss := Finset.sum_nonneg pos
  have rate : dd = u.jump - u.tangential - ∑ e, c e := u.variation
  refine ⟨by linarith [u.poincare],?_⟩
  intro zero
  have eq : ∑ e, c e = 0 := by linarith [u.poincare]
  have edges (e : E) : d₁ (u.a e) (u.b e) = d₀ (u.a e) (u.b e) := by
    have q := (Finset.sum_eq_zero_iff_of_nonneg pos).mp eq e (Finset.mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp q).resolve_left (u.pos e).ne'))
  apply all_chords (A:=u.A) (B:=u.B) _ u.r u.span _ _ u.rate
  intro f low
  rcases low.lt_or_eq with lt|same
  · left
    refine ⟨lt,?_⟩
    rcases u.small f lt with h|⟨e,h⟩
    · rw [h];intro x hx y _
      have ex : x = 0 := hx
      rw [ex];simp
    rw [h]
    apply on_generators
    intro x hx y hy
    rw [Set.mem_singleton_iff.mp hx,Set.mem_singleton_iff.mp hy,u.rate,edges,sub_self]
  · right
    obtain ⟨p,hp⟩ := u.tests edges f same
    exact ⟨p,by linarith⟩

theorem strict (u : Slice V F W E d₀ d₁ dd) (ne : d₀ ≠ d₁) : dd < 0 := by
  have h := slice_result u
  exact lt_of_le_of_ne h.1 (fun e => ne (h.2 e))

/-- The parameter derivative g extends continuously to the starting
point. Differentiability at the two endpoints is not needed. -/
theorem anchored {f g h : ℝ → ℝ}
    (val : ContinuousOn f (Icc 0 1)) (der : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt f (g t) t)
    (start : ContinuousOn g (Ico 0 1)) (second : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g (h t) t)
    (slices : ∀ t ∈ Ioo (0:ℝ) 1, Nonempty (Slice V F W E d₀ d₁ (h t)))
    (init : g 0 ≤ 0) : f 1 ≤ f 0 ∧ (f 0 ≤ f 1 → d₀ = d₁) := by
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f g zero_lt_one val der
  obtain ⟨s,hs,d⟩ := exists_hasDerivAt_eq_slope g h ht.1
    (start.mono (show Icc 0 t ⊆ Ico 0 1 from fun _ hx =>
      ⟨hx.1,lt_of_le_of_lt hx.2 ht.2⟩)) (fun s z => second s ⟨z.1,z.2.trans ht.2⟩)
  obtain ⟨u⟩ := slices s ⟨hs.1,hs.2.trans ht.2⟩
  have a := slice_result u
  rw [sub_zero,div_one] at eq
  have e := (eq_div_iff (sub_pos.mpr ht.1).ne').mp d
  have le := mul_nonpos_of_nonpos_of_nonneg a.1 (sub_pos.mpr ht.1).le
  refine ⟨by linarith,?_⟩
  intro q
  exact a.2 ((mul_eq_zero.mp (show h s*(t-0) = 0 by linarith)).resolve_right
    (sub_pos.mpr ht.1).ne')

#print axioms slice_result
#print axioms strict
#print axioms anchored
end WinterStrict
