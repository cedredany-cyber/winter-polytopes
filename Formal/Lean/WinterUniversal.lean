module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Formal.Lean.WinterStrict

@[expose] public section
open Set Filter Topology WinterStrict
noncomputable section
namespace WinterUniversal
set_option maxHeartbeats 850000
variable {V W E : Type} [AddCommGroup W] [Module ℝ W]
abbrev SQ (V : Type) := V → V → ℝ
def dist (K : SQ V) (i j : V) := K i i + K j j - 2*K i j

theorem anchored_gram {i : V} {K L : SQ V} (k : ∀ j, K i j = 0)
    (l : ∀ j, L i j = 0) (e : dist K = dist L) : K = L := by
  have d (j : V) : K j j = L j j := by
    have h := congrFun (congrFun e i) j
    simpa [dist,k,l] using h
  funext x y
  have h := congrFun (congrFun e x) y
  unfold dist at h
  linarith [d x,d y]

/-- The active set and the number of faces may change with the parameter. -/
structure Segment (V W : Type) [AddCommGroup W] [Module ℝ W] (K L : SQ V) where
  f : ℝ → ℝ
  cont : ContinuousOn f (Icc 0 1)
  data : ∀ s ∈ Ioo (0:ℝ) 1, ∃ n m : ℕ,
    Nonempty (Slice V (Fin n) W (Fin m) (dist K) (dist L) (deriv (deriv f) s))

variable {K L : SQ V}
theorem concave (R : Segment V W K L) {i : V} (hk : ∀ j, K i j = 0)
    (hl : ∀ j, L i j = 0) (ne : K ≠ L) : StrictConcaveOn ℝ (Icc 0 1) R.f := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) R.cont ?_
  rw [interior_Icc]
  intro s hs
  obtain ⟨_,_,⟨u⟩⟩ := R.data s hs
  exact strict u (fun eq => ne (anchored_gram hk hl eq))

variable [Fintype E]
structure Origin (R : Segment V W K L) (a b : E → V) where
  g : ℝ → ℝ
  start : ContinuousOn g (Ico 0 1)
  df : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt R.f (g t) t
  dg : ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt g (deriv (deriv R.f) t) t
  w : E → ℝ
  pos : ∀ e, 0 ≤ w e
  init : g 0 = (∑ e, w e * (dist L (a e) (b e) - dist K (a e) (b e)))/2

variable {a b : E → V} {R : Segment V W K L}

theorem major (O : Origin R a b)
    (budgets : ∀ e, dist L (a e) (b e) ≤ dist K (a e) (b e)) :
    R.f 1 ≤ R.f 0 ∧ (R.f 0 ≤ R.f 1 → dist K = dist L) := by
  have init : O.g 0 ≤ 0 := by
    rw [O.init]
    exact div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos (fun e _ =>
      mul_nonpos_of_nonneg_of_nonpos (O.pos e) (sub_nonpos.mpr (budgets e)))) zero_le_two
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope R.f O.g zero_lt_one R.cont O.df
  obtain ⟨s,hs,d⟩ := exists_hasDerivAt_eq_slope O.g (deriv (deriv R.f)) ht.1
    (O.start.mono (show Icc 0 t ⊆ Ico 0 1 from fun _ hx =>
      ⟨hx.1,lt_of_le_of_lt hx.2 ht.2⟩)) (fun s z => O.dg s ⟨z.1,z.2.trans ht.2⟩)
  obtain ⟨_,_,⟨u⟩⟩ := R.data s ⟨hs.1,hs.2.trans ht.2⟩
  have h := slice_result u
  rw [sub_zero,div_one] at eq
  have r := (eq_div_iff (sub_pos.mpr ht.1).ne').mp d
  have le := mul_nonpos_of_nonpos_of_nonneg h.1 (sub_pos.mpr ht.1).le
  refine ⟨by linarith,?_⟩
  intro q
  exact h.2 ((mul_eq_zero.mp (show deriv (deriv R.f) s*(t-0) = 0 by linarith)).resolve_right
    (sub_pos.mpr ht.1).ne')

theorem optimal_gram (O : Origin R a b) {i : V} (hk : ∀ j, K i j = 0)
    (hl : ∀ j, L i j = 0) (budgets : ∀ e, dist L (a e) (b e) ≤ dist K (a e) (b e))
    (best : R.f 0 ≤ R.f 1) : K = L :=
  anchored_gram hk hl ((major O budgets).2 best)

theorem winter_any {U : Type} [AddCommGroup U] [Module ℝ U]
    {S : Segment V U L K} (P : Origin R a b) (Q : Origin S a b)
    (Φ : (V → ℝ) → SQ V → ℝ) (α β : V → ℝ)
    (p : R.f 0 = Φ α K) (p' : R.f 1 = Φ α L)
    (q : S.f 0 = Φ β L) (q' : S.f 1 = Φ β K)
    (masses : ∀ i, α i = β i)
    (edges : ∀ e, dist K (a e) (b e) = dist L (a e) (b e)) : dist K = dist L := by
  have h := funext masses
  subst β
  have back := (major Q (fun e => (edges e).le)).1
  apply (major P (fun e => (edges e).ge)).2
  rw [p,p',←q',←q]
  exact back

#print axioms anchored_gram
#print axioms concave
#print axioms major
#print axioms optimal_gram
#print axioms winter_any
end WinterUniversal
