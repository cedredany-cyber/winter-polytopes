module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group10
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/- Source file Formal/Lean/WinterCorners.lean -/
section

/-!
Select two actual incident exposed edges spanning each two-dimensional
winner face. One local test at their common vertex is then sufficient.
-/
open Set WinterFaces WinterNormals Classical
noncomputable section
namespace WinterCells
set_option maxHeartbeats 850000
variable {V W : Type} [AddCommGroup W] [Module ℝ W]
variable {s : Finset V} {p : V → W} {b : V → ℝ}

/-- Every label strictly wins for some choice of covector. -/
def Live (s : Finset V) (p : V → W) (b : V → ℝ) : Prop :=
  ∀ i ∈ s, ∃ d : Cov W, ∀ j ∈ s, i ≠ j → score p b d j < score p b d i

def Exposed (s : Finset V) (p : V → W) : Prop :=
  ∀ i ∈ s, ∃ d : Cov W, ∀ j ∈ s, i ≠ j → d (p j) < d (p i)

theorem exposed (live : Live s p b) (f : Face s p b) : Exposed f.val p := by
  obtain ⟨x,hx⟩ := f.property
  rw [← hx]
  intro i hi
  obtain ⟨d,hd⟩ := live i (wins.mp hi).1
  refine ⟨d-x,?_⟩
  intro j hj ne
  have a := hd j (wins.mp hj).1 ne
  have e := tied hi hj
  unfold score at a e
  simp only [LinearMap.sub_apply]
  linarith

theorem distinct (live : Exposed s p) {i j : V} (hi : i ∈ s) (hj : j ∈ s)
    (ne : i ≠ j) : p i - p j ≠ 0 := by
  obtain ⟨d,h⟩ := live i hi
  exact sub_ne_zero.mpr (fun e => (h j hj ne).ne (congrArg d e.symm))

theorem exposed_sub (live : Exposed s p) {t : Finset V} (sub : t ⊆ s) : Exposed t p := by
  intro i hi
  obtain ⟨d,hd⟩ := live i (sub hi)
  exact ⟨d,fun j hj => hd j (sub hj)⟩

/-- No third strict winner can be collinear with a tied pair. -/
theorem no_third (live : Exposed s p) {i j k : V} (hi : i ∈ s) (hj : j ∈ s)
    (hk : k ∈ s) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    p k - p i ∉ Submodule.span ℝ ({p j - p i} : Set W) := by
  intro bad
  obtain ⟨t,e⟩ := Submodule.mem_span_singleton.mp bad
  have rel (d : Cov W) : t * (d (p j) - d (p i)) = d (p k) - d (p i) := by
    simpa using congrArg d e
  obtain ⟨u,hu⟩ := live i hi
  obtain ⟨v,hv⟩ := live j hj
  obtain ⟨w,hw⟩ := live k hk
  have pos : 0 < t := by
    by_contra! h
    linarith [rel u,hu k hk ik,mul_nonneg_of_nonpos_of_nonpos h
      (sub_nonpos.mpr (hu j hj ij).le)]
  have lt : t < 1 := by
    by_contra! h
    linarith [rel v,hv k hk jk,mul_le_mul_of_nonneg_right h
      (sub_nonneg.mpr (hv i hi ij.symm).le)]
  linarith [rel w,mul_pos pos (sub_pos.mpr (hw j hj jk.symm)),
    mul_pos (sub_pos.mpr lt) (sub_pos.mpr (hw i hi ik.symm))]

theorem nonzero_chord (nz : plane p s ≠ ⊥) :
    ∃ i ∈ s, ∃ j ∈ s, p i - p j ≠ 0 := by
  by_contra! h
  apply nz
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,j,hj,rfl⟩
  exact h i hi j hj

variable [FiniteDimensional ℝ W]

theorem thin (live : Exposed s p) (low : Module.finrank ℝ (plane p s) < 2)
    (nz : plane p s ≠ ⊥) :
    ∃ i j : V, i ≠ j ∧ s = {i,j} ∧
      plane p s = Submodule.span ℝ ({p j - p i} : Set W) := by
  obtain ⟨j,hj,i,hi,n⟩ := nonzero_chord nz
  have ij : i ≠ j := by rintro rfl; simp at n
  have le : Submodule.span ℝ ({p j - p i} : Set W) ≤ plane p s :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (chord p hj hi)
  have eq := le.eq_or_lt.resolve_right (fun l => by
    have q := Submodule.finrank_lt_finrank_of_lt l
    rw [finrank_span_singleton n] at q
    omega)
  refine ⟨i,j,ij,?_,eq.symm⟩
  ext k
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hk
    by_contra! bad
    exact no_third live hi hj hk ij bad.1.symm bad.2.symm (eq.symm ▸ chord p hk hi)
  · rintro (rfl|rfl) <;> assumption

theorem first_edge (hs : s.Nonempty) (live : Exposed s p)
    (two : Module.finrank ℝ (plane p s) = 2) :
    ∃ (x : Cov W) (i j : V), i ≠ j ∧ win s (fun k => x (p k)) = {i,j} ∧
      plane p (win s (fun k => x (p k))) < plane p s := by
  have nz : plane p s ≠ ⊥ := fun h => by
    rw [Submodule.finrank_eq_zero.mpr h] at two
    omega
  obtain ⟨z,hz,zn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
  obtain ⟨x,hx,lt,ker⟩ := facet hs p hz zn
  have non : plane p (win s (fun k => x (p k))) ≠ ⊥ := by
    intro bad
    have le : plane p s ≤ Submodule.span ℝ ({z} : Set W) := by
      intro v hv
      have m := ker (v - x v • z) ((plane p s).sub_mem hv ((plane p s).smul_mem _ hz))
        (by simp [hx])
      rw [bad,Submodule.mem_bot,sub_eq_zero] at m
      exact Submodule.mem_span_singleton.mpr ⟨x v,m.symm⟩
    have q := Submodule.finrank_mono le
    rw [finrank_span_singleton zn,two] at q
    omega
  have low := Submodule.finrank_lt_finrank_of_lt lt
  rw [two] at low
  obtain ⟨i,j,ne,e,_⟩ := thin (exposed_sub live (fun _ q => (wins.mp q).1)) low non
  exact ⟨x,i,j,ne,e,lt⟩

set_option pp.fullNames true in
#print axioms no_third
set_option pp.fullNames true in
#print axioms thin
set_option pp.fullNames true in
#print axioms first_edge

/-- Two incident exposed edges are sufficient. Start at a point exposing
one edge, then use first contact from its endpoint in the opposite direction. -/
theorem corner (hs : s.Nonempty) (live : Exposed s p)
    (two : Module.finrank ℝ (plane p s) = 2) :
    ∃ (i j k : V) (x y : Cov W), i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
       win s (fun a => x (p a)) = {i,j} ∧ win s (fun a => y (p a)) = {i,k} ∧
       plane p s = Submodule.span ℝ ({p j - p i,p k - p i} : Set W) := by
  obtain ⟨x,i,j,ij,e,lt⟩ := first_edge hs live two
  have xi : i ∈ win s (fun a => x (p a)) := by rw [e]; simp
  have xj : j ∈ win s (fun a => x (p a)) := by rw [e]; simp
  have hi := (wins.mp xi).1
  have hj := (wins.mp xj).1
  have eq : x (p i) = x (p j) := tied (g:=fun a => x (p a)) xi xj
  obtain ⟨d,hd⟩ := live i hi
  have di : i ∈ win s (fun a => d (p a)) := by
    refine wins.mpr ⟨hi,fun a ha => ?_⟩
    by_cases ia : i = a
    · rw [ia]
    · exact (hd a ha ia).le
  have only (a) (ha : a ∈ win s (fun a => d (p a))) : i = a := by
    by_contra h
    exact (hd a (wins.mp ha).1 h).ne (tied (g:=fun a => d (p a)) ha di)
  have up : ∃ a ∈ s, -x (p i) < -x (p a) := by
    by_contra! h
    apply lt.not_ge
    apply plane_mono
    intro a ha
    exact (tied_iff xi).mpr ⟨ha,le_antisymm ((wins.mp xi).2 a ha)
      (neg_le_neg_iff.mp (h a ha))⟩
  obtain ⟨t,_,h⟩ := first_contact (h:=fun a => -x (p a)) di
    (fun a ha => by rw [only a ha]) up
  let y := d - t • x
  have g : (fun a => d (p a) + t * -x (p a)) = (fun a => y (p a)) := by
    funext a
    simp [y,sub_eq_add_neg]
  rw [g] at h
  let u := win s (fun a => y (p a))
  have ui : i ∈ u := h.1 di
  obtain ⟨k,uk,kn⟩ := Finset.exists_of_ssubset h
  have ik : i ≠ k := fun e => kn (e ▸ di)
  have yi : y (p j) < y (p i) := by
    simp only [y,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,eq]
    exact sub_lt_sub_right (hd j hj ij) _
  have jk : j ≠ k := by
    rintro rfl
    exact yi.ne (tied (g:=fun a => y (p a)) uk ui)
  have l : plane p u < plane p s := by
    refine lt_of_le_not_ge (plane_mono p (fun _ q => (wins.mp q).1)) ?_
    have a : plane p u ≤ y.ker := planar (fun _ h₁ _ h₂ => tied (g:=fun a => y (p a)) h₁ h₂)
    intro bad
    have q := LinearMap.mem_ker.mp (a (bad (chord p hj hi)))
    rw [map_sub,sub_eq_zero] at q
    exact yi.ne q
  have hk := (wins.mp uk).1
  have low := Submodule.finrank_lt_finrank_of_lt l
  rw [two] at low
  have nz : plane p u ≠ ⊥ := fun h' => distinct live hi hk ik
    (show p i - p k ∈ (⊥ : Submodule ℝ W) from h' ▸ chord p ui uk)
  obtain ⟨a,c,_,eu,_⟩ := thin (exposed_sub live (fun _ q => (wins.mp q).1)) low nz
  change u = {a,c} at eu
  have e' : u = {i,k} := by
    have au : i = a ∨ i = c := by simpa [eu] using ui
    have ku : k = a ∨ k = c := by change k ∈ u at uk; simpa [eu] using uk
    rw [eu]
    ext z
    simp only [Finset.mem_insert,Finset.mem_singleton]
    grind
  refine ⟨i,j,k,x,y,ij,ik,jk,e,e',?_⟩
  let U := Submodule.span ℝ ({p j - p i} : Set W)
  let T := Submodule.span ℝ ({p j - p i,p k - p i} : Set W)
  have lt' : U < T := by
    apply lt_of_le_not_ge
    · exact Submodule.span_mono (by simp)
    · exact fun q => no_third live hi hj hk ij ik jk
        (q (Submodule.subset_span (by simp)))
  have ge : 1 < Module.finrank ℝ T := by
    have h' := Submodule.finrank_lt_finrank_of_lt lt'
    unfold U at h'
    rwa [finrank_span_singleton (distinct live hj hi ij.symm)] at h'
  have le : T ≤ plane p s := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases (show z = p j - p i ∨ z = p k - p i from hz) with rfl|rfl
    · exact chord p hj hi
    · exact chord p hk hi
  exact (Submodule.eq_of_le_of_finrank_le le (by omega)).symm

set_option pp.fullNames true in
#print axioms corner
end WinterCells

open scoped RealInnerProductSpace
namespace WinterCells
variable {V W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [FiniteDimensional ℝ W]

theorem riesz (d : Cov W) : ∃ x : W, ∀ v, d v = ⟪v,x⟫ := by
  have inj : Function.Injective (innerₗ W) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    exact (inner_self_eq_zero (𝕜:=ℝ)).mp (show (innerₗ W v) v = 0 by rw [hv]; rfl)
  have h : Module.finrank ℝ W = Module.finrank ℝ (W →ₗ[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm
  obtain ⟨x,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h).mp inj d
  exact ⟨x,fun v => real_inner_comm _ _⟩

/- The order-independent enumeration of active (strictly exposed) pairs. -/
variable {E : Type} [Fintype V] {r : V → W} {b : V → ℝ} {e f : E → V}

def Covered (r : V → W) (b : V → ℝ) (e f : E → V) : Prop :=
  ∀ i j, i ≠ j → (∃ x : W, ⟪r i,x⟫ + b i = ⟪r j,x⟫ + b j ∧
     ∀ k, k ≠ i → k ≠ j → ⟪r k,x⟫ + b k < ⟪r i,x⟫ + b i) →
    ∃ a, (e a = i ∧ f a = j) ∨ (e a = j ∧ f a = i)

theorem covered_pair (cover : Covered r b e f) (q : Face Finset.univ r b)
    {i j : V} (ij : i ≠ j) (pair : q.val = {i,j}) :
    ∃ a, (e a = i ∧ f a = j) ∨ (e a = j ∧ f a = i) := by
  obtain ⟨d,h⟩ := q.property
  obtain ⟨x,hx⟩ := riesz d
  have eq := h.trans pair
  have hi : i ∈ win Finset.univ (score r b d) := by rw [eq];simp
  have hj : j ∈ win Finset.univ (score r b d) := by rw [eq];simp
  refine cover i j ij ⟨x,?_,?_⟩
  · simpa [score,hx] using tied hi hj
  · intro k ki kj
    have ne : k ∉ win Finset.univ (score r b d) := by rw [eq];simp [ki,kj]
    have lt := lt_of_le_of_ne ((wins.mp hi).2 k (Finset.mem_univ _))
      (fun z => ne ((tied_iff hi).mpr ⟨Finset.mem_univ _,z⟩))
    simpa [score,hx] using lt

omit [FiniteDimensional ℝ W] [Fintype V] in
theorem reverse_span (x y : W) : Submodule.span ℝ ({x-y} : Set W) =
    Submodule.span ℝ ({y-x} : Set W) := by
  apply le_antisymm <;> apply (Submodule.span_singleton_le_iff_mem _ _).mpr <;>
    apply Submodule.mem_span_singleton.mpr <;> exact ⟨-1,by simp⟩

theorem small_face (live : Live Finset.univ r b) (cover : Covered r b e f)
    (q : Face Finset.univ r b) (low : dim q < 2) :
    plane r q.val = ⊥ ∨ ∃ a, plane r q.val =
      Submodule.span ℝ ({r (e a) - r (f a)} : Set W) := by
  by_cases nz : plane r q.val = ⊥
  · exact Or.inl nz
  obtain ⟨i,j,ij,h,span⟩ := thin (exposed live q) low nz
  obtain ⟨a,u|u⟩ := covered_pair cover q ij h
  · exact Or.inr ⟨a,by rw [u.1,u.2,span,reverse_span]⟩
  · exact Or.inr ⟨a,by rw [u.1,u.2,span]⟩

/-- Only the linear coefficient of a single boundary test is prescribed
up to a positive factor. Reversing the sign of a test reverses that
coefficient. The factor absorbs its trace and the normalization by area. -/
def CornerTest (B : Form W) (r : V → W) (b : V → ℝ) (gap : ℝ) : Prop :=
  ∀ q : Face Finset.univ r b, dim q = 2 →
    ∀ (i j k : V) (x y : Cov W), i ≠ j → i ≠ k → j ≠ k →
    win q.val (fun a => x (r a)) = {i,j} →
    win q.val (fun a => y (r a)) = {i,k} →
    ∃ m A : ℝ, 0 < m ∧ ∀ t : ℝ, 0 ≤ gap + 2*t*(m*B (r j-r i) (r k-r i)) + t^2*A

omit [FiniteDimensional ℝ W] [Fintype V] in
theorem pair_test (B : Form W) (sym : ∀ u v, B u v = B v u)
    (u v : W) (un : u ≠ 0) (vn : v ∉ Submodule.span ℝ ({u} : Set W))
    (uu : B u u = 0) (vv : B v v = 0) (gap m A : ℝ) (pos : 0 < m)
    (test : ∀ t : ℝ, 0 ≤ gap + 2*t*(m*B u v) + t^2*A) :
    ∃ p : Polygon B (Submodule.span ℝ ({u,v} : Set W)), p.gap = gap := by
  obtain ⟨d,dn,flat⟩ := separate vn
  obtain ⟨a,au⟩ := Module.Projective.exists_dual_eq_one ℝ un
  have du := LinearMap.mem_ker.mp (flat (Submodule.subset_span (by simp : u ∈ ({u} : Set W))))
  let edge (i : ℕ) := if i = 0 then u else v
  let omega (i : ℕ) := if i = 0 then (0 : ℝ) else B u v
  let area (x y : W) := (d x * a y - d y * a x) / d v
  refine ⟨⟨2,edge,omega,area,fun _ => m,?_,?_,fun _ _ => pos,gap,?_⟩,rfl⟩
  · congr 1
    ext z
    constructor
    · rintro (rfl|rfl)
      · exact ⟨0,by decide,rfl⟩
      · exact ⟨1,by decide,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      unfold edge
      split <;> simp
  · intro i hi j hj
    have ii : i = 0 ∨ i = 1 := by omega
    have jj : j = 0 ∨ j = 1 := by omega
    rcases ii with rfl|rfl <;> rcases jj with rfl|rfl <;>
      simp [edge,omega,area,du,au,dn,uu,vv,sym v u]
  · intro i hi
    have eq : i = 0 := by omega
    exact ⟨A,by simpa [omega,eq] using test⟩

set_option pp.fullNames true in
#print axioms riesz
set_option pp.fullNames true in
#print axioms covered_pair
set_option pp.fullNames true in
#print axioms small_face
set_option pp.fullNames true in
#print axioms pair_test

variable [Nonempty V]

omit [FiniteDimensional ℝ W] [Nonempty V] in
theorem live_of_strict
    (live : ∀ i, ∃ x : W, ∀ j, i ≠ j → ⟪r j,x⟫ + b j < ⟪r i,x⟫ + b i) :
    Live Finset.univ r b := by
  intro i _
  obtain ⟨x,h⟩ := live i
  refine ⟨innerₗ W x,?_⟩
  intro j _ ne
  change ⟪x,r j⟫ + b j < ⟪x,r i⟫ + b i
  rw [real_inner_comm,real_inner_comm (r i)]
  exact h j ne

theorem polygon_test {B : Form W} {gap : ℝ} (sym : ∀ u v, B u v = B v u)
    (live : Live Finset.univ r b) (cover : Covered r b e f)
    (flat : ∀ a, B (r (e a) - r (f a)) (r (e a) - r (f a)) = 0)
    (test : CornerTest B r b gap) (q : Face Finset.univ r b) (two : dim q = 2) :
    ∃ p : Polygon B (plane r q.val), p.gap = gap := by
  have act := exposed live q
  obtain ⟨i,j,k,x,y,ij,ik,jk,ex,ey,span⟩ :=
    corner (face_nonempty Finset.univ_nonempty q) act two
  obtain ⟨m,A,pos,bound⟩ := test q two i j k x y ij ik jk ex ey
  have hi : i ∈ q.val := (wins.mp (show i ∈ win q.val (fun a => x (r a)) by rw [ex];simp)).1
  have hj : j ∈ q.val := (wins.mp (show j ∈ win q.val (fun a => x (r a)) by rw [ex];simp)).1
  have hk : k ∈ q.val := (wins.mp (show k ∈ win q.val (fun a => y (r a)) by rw [ey];simp)).1
  have edge (z : Cov W) (l : V) (ne : i ≠ l)
      (ties : win q.val (fun a => z (r a)) = {i,l}) :
      B (r l-r i) (r l-r i) = 0 := by
    obtain ⟨g,eg⟩ := subface Finset.univ_nonempty q z
    obtain ⟨a,u|u⟩ := covered_pair cover g ne (eg.trans ties)
    · have h := flat a
      rw [u.1,u.2] at h
      rw [← neg_sub (r i) (r l),map_neg,map_neg,LinearMap.neg_apply,neg_neg,h]
    · simpa [u.1,u.2] using flat a
  rw [span]
  exact pair_test B sym _ _ (distinct act hj hi ij.symm) (no_third act hi hj hk ij ik jk)
    (edge x j ij ex) (edge y k ik ey) gap m A pos bound

variable [Fintype E]

/-- From Euclidean scores to the strictness theorem. Neither the cell,
the face family, the reduction, the edge spanning property nor the
polygon certificate need to be supplied. The analytic input at a corner
is the scalar boundary inequality in CornerTest. -/
def makeSlice {d₀ d₁ : V → V → ℝ} {dd : ℝ}
    (B : Form W) (r : V → W) (b : V → ℝ) (e f : E → V) (coeff : E → ℝ)
    (tangential jump : ℝ) (sym : ∀ u v, B u v = B v u)
    (rate : ∀ i j, B (r i-r j) (r i-r j) = d₁ i j - d₀ i j)
    (live : ∀ i, ∃ x : W, ∀ j, i ≠ j → ⟪r j,x⟫ + b j < ⟪r i,x⟫ + b i)
    (cover : ∀ i j, i ≠ j → (∃ x : W, ⟪r i,x⟫ + b i = ⟪r j,x⟫ + b j ∧
        ∀ k, k ≠ i → k ≠ j → ⟪r k,x⟫ + b k < ⟪r i,x⟫ + b i) →
        ∃ a, (e a = i ∧ f a = j) ∨ (e a = j ∧ f a = i))
    (pos : ∀ a, 0 < coeff a) (poincare : jump ≤ tangential)
    (variation : dd = jump - tangential -
        ∑ a, coeff a * (d₁ (e a) (f a) - d₀ (e a) (f a))^2)
    (test : (∀ a, d₁ (e a) (f a) = d₀ (e a) (f a)) →
       CornerTest B r b (tangential-jump)) :
    WinterStrict.Slice V (Face Finset.univ r b) W E d₀ d₁ dd := by
  have l := live_of_strict live
  refine ⟨B,family Finset.univ_nonempty r b,r,?_,rate,e,f,coeff,pos,tangential,jump,
    poincare,variation,small_face l cover,?_⟩
  · intro i j
    rw [top_plane]
    exact chord r (Finset.mem_univ _) (Finset.mem_univ _)
  · intro flat
    exact polygon_test sym l cover (fun a => by rw [rate,flat,sub_self]) (test flat)

set_option pp.fullNames true in
#print axioms live_of_strict
set_option pp.fullNames true in
#print axioms polygon_test
set_option pp.fullNames true in
#print axioms makeSlice

end WinterCells
end
end

/- Source file Formal/Lean/WinterConormal.lean -/
section

/-!
The geometric boundary flux at a polygonal junction. For incident
directions u and v, point the conormal of the u-sheet towards v.
The two normalizations by edge length and by conormal length have
the same product. The weak scalar test with this flux implies CornerTest.
-/
open Set WinterFaces WinterNormals Classical
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCells
set_option maxHeartbeats 850000

variable {V W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def conormal (u v : W) := v - (⟪v,u⟫ / ⟪u,u⟫) • u

theorem normal_orth {u v : W} (un : u ≠ 0) : ⟪conormal u v,u⟫ = 0 := by
  rw [conormal,inner_sub_left,real_inner_smul_left,
    div_mul_cancel₀ _ (real_inner_self_pos.mpr un).ne',sub_self]

theorem normal_pos {u v : W} (vn : v ∉ Submodule.span ℝ ({u} : Set W)) :
    conormal u v ≠ 0 := by
  intro h
  exact vn (Submodule.mem_span_singleton.mpr ⟨_,(sub_eq_zero.mp h).symm⟩)

theorem normal_eval {u v : W} (un : u ≠ 0) :
    ⟪conormal u v,v⟫ = ‖conormal u v‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_rhs => rhs; unfold conormal
  rw [inner_sub_right,real_inner_smul_right,normal_orth un,mul_zero,sub_zero]

def doubleArea (u v : W) := ‖u‖ * ‖conormal u v‖

theorem area_sq {u v : W} (un : u ≠ 0) :
    doubleArea u v ^ 2 = ‖u‖^2 * ‖v‖^2 - ⟪u,v⟫^2 := by
  have hn := (real_inner_self_pos.mpr un).ne'
  rw [doubleArea,mul_pow,← normal_eval un,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,conormal,inner_sub_left,real_inner_smul_left,real_inner_comm u v]
  field_simp

theorem area_sym {u v : W} (un : u ≠ 0) (vn : v ≠ 0) :
    doubleArea u v = doubleArea v u := by
  apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  change doubleArea u v ^ 2 = doubleArea v u ^ 2
  rw [area_sq un,area_sq vn,real_inner_comm u v,mul_comm]

def sheetFlux (u v w : W) := ⟪w,conormal u v⟫ / doubleArea u v

theorem flux_add {u v a c : W} (un : u ≠ 0) (vn : v ≠ 0)
    (ua : ⟪a,u⟫ = 0) (vc : ⟪c,v⟫ = 0) :
    sheetFlux u v a + sheetFlux v u c = (⟪a,v⟫ + ⟪c,u⟫) / doubleArea u v := by
  unfold sheetFlux
  rw [area_sym vn un,← add_div]
  simp [conormal,inner_sub_right,real_inner_smul_right,ua,vc]

variable [FiniteDimensional ℝ W] {s : Finset V} {r : V → W}

theorem spans_pair {u v : W} {S : Submodule ℝ W}
    (hu : u ∈ S) (hv : v ∈ S) (un : u ≠ 0)
    (vn : v ∉ Submodule.span ℝ ({u} : Set W)) (two : Module.finrank ℝ S = 2) :
    S = Submodule.span ℝ ({u,v} : Set W) := by
  let T := Submodule.span ℝ ({u,v} : Set W)
  have lt : Submodule.span ℝ ({u} : Set W) < T := by
    refine lt_of_le_not_ge (Submodule.span_mono (by simp)) ?_
    exact fun q => vn (q (Submodule.subset_span (by simp)))
  have ge := Submodule.finrank_lt_finrank_of_lt lt
  rw [finrank_span_singleton un] at ge
  have le : T ≤ S := by
    apply Submodule.span_le.mpr
    intro z hz
    rcases (show z = u ∨ z = v from hz) with rfl|rfl <;> assumption
  exact (Submodule.eq_of_le_of_finrank_le le (by omega)).symm

/-- The negative conormal points strictly into the two-winner sheet in
the transverse plane. This verifies the sign even at a multiple junction. -/
theorem normal_exposes (live : Exposed s r) (two : Module.finrank ℝ (plane r s) = 2)
    {i j k : V} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hk : k ∈ s) (x : Cov W) (pair : win s (fun a => x (r a)) = {i,j}) :
    win s (fun a => -⟪conormal (r j-r i) (r k-r i),r a⟫) = {i,j} := by
  have xi : i ∈ win s (fun a => x (r a)) := by rw [pair];simp
  have xj : j ∈ win s (fun a => x (r a)) := by rw [pair];simp
  have hi := (wins.mp xi).1
  have hj := (wins.mp xj).1
  let u := r j-r i
  let v := r k-r i
  let n := conormal u v
  have un : u ≠ 0 := distinct live hj hi ij.symm
  have vn : v ∉ Submodule.span ℝ ({u} : Set W) := no_third live hi hj hk ij ik jk
  have nu : ⟪n,u⟫ = 0 := normal_orth un
  have nv : 0 < ⟪n,v⟫ := by
    rw [show ⟪n,v⟫ = ‖n‖^2 from normal_eval un]
    exact sq_pos_of_pos (norm_pos_iff.mpr (normal_pos vn))
  have xu : x u = 0 := by
    rw [show u = r j - r i from rfl,map_sub,sub_eq_zero]
    exact tied (g:=fun a => x (r a)) xj xi
  have xv : x v < 0 := by
    have kn : k ∉ win s (fun a => x (r a)) := by rw [pair];simp [ik.symm,jk.symm]
    rw [show v = r k - r i from rfl,map_sub,sub_neg]
    exact lt_of_le_of_ne ((wins.mp xi).2 k hk)
      (fun z => kn ((tied_iff xi).mpr ⟨hk,z⟩))
  have ord (a) (ha : a ∈ s) :
      0 ≤ ⟪n,r a-r i⟫ ∧ (⟪n,r a-r i⟫ = 0 ↔ x (r a-r i) = 0) := by
    have hu : u ∈ plane r s := chord r hj hi
    have hv : v ∈ plane r s := chord r hk hi
    have m := chord r ha hi
    have le : x (r a-r i) ≤ 0 := by rw [map_sub,sub_nonpos]; exact (wins.mp xi).2 a ha
    rw [spans_pair hu hv un vn two] at m
    obtain ⟨c,d,h⟩ := Submodule.mem_span_pair.mp m
    rw [← h,map_add,map_smul,map_smul,xu,smul_zero,zero_add,smul_eq_mul] at le
    have dp : 0 ≤ d := by
      by_contra! h'
      exact (mul_pos_of_neg_of_neg h' xv).not_ge le
    rw [← h,inner_add_right,real_inner_smul_right,real_inner_smul_right,nu,mul_zero,zero_add,
      map_add,map_smul,map_smul,xu,smul_zero,zero_add,smul_eq_mul]
    exact ⟨mul_nonneg dp nv.le,by simp [nv.ne',xv.ne]⟩
  have ni : i ∈ win s (fun a => -⟪n,r a⟫) := by
    refine wins.mpr ⟨hi,fun a ha => neg_le_neg ?_⟩
    have zz := (ord a ha).1
    rwa [inner_sub_right,sub_nonneg] at zz
  rw [← pair]
  ext a
  rw [tied_iff ni,tied_iff xi]
  apply and_congr_right
  intro ha
  have t := (ord a ha).2
  rwa [inner_sub_right,map_sub,sub_eq_zero,sub_eq_zero,← neg_inj] at t

set_option pp.fullNames true in
#print axioms normal_exposes
set_option pp.fullNames true in
#print axioms flux_add

variable [Fintype V] {b : V → ℝ}

/-- The analytic input at a corner. Here w is the actual velocity of
the sites. The trace factor m is positive. Both sheet terms are written
using the conormal at the common junction, divided by its norm and the
length of the corresponding edge. -/
def FluxTest (r w : V → W) (b : V → ℝ) (gap : ℝ) : Prop :=
  ∀ q : Face Finset.univ r b, dim q = 2 →
    ∀ i j k : V, i ≠ j → i ≠ k → j ≠ k →
    win q.val (fun a => -⟪conormal (r j-r i) (r k-r i),r a⟫) = {i,j} →
    win q.val (fun a => -⟪conormal (r k-r i) (r j-r i),r a⟫) = {i,k} →
    ∃ m A : ℝ, 0 < m ∧ ∀ t : ℝ, 0 ≤ gap + 2*t*(m*(
      sheetFlux (r j-r i) (r k-r i) (w j-w i) +
      sheetFlux (r k-r i) (r j-r i) (w k-w i))) + t^2*A

variable [Nonempty V] {E : Type} {e f : E → V}

/-- Convert the weak test in physical conormal coordinates to the
mixed coefficient used by the geometric induction. -/
theorem corner_of_flux {B : Form W} {w : V → W} {gap : ℝ}
    (live : Live Finset.univ r b) (cover : Covered r b e f)
    (rate : ∀ i j k, B (r j-r i) (r k-r i) =
      ⟪w j-w i,r k-r i⟫ + ⟪w k-w i,r j-r i⟫)
    (flat : ∀ a, B (r (e a) - r (f a)) (r (e a) - r (f a)) = 0)
    (test : FluxTest r w b gap) : CornerTest B r b gap := by
  intro q two i j k x y ij ik jk ex ey
  have act := exposed live q
  have hi : i ∈ q.val := (wins.mp (show i ∈ win q.val (fun a => x (r a)) by rw [ex];simp)).1
  have hj : j ∈ q.val := (wins.mp (show j ∈ win q.val (fun a => x (r a)) by rw [ex];simp)).1
  have hk : k ∈ q.val := (wins.mp (show k ∈ win q.val (fun a => y (r a)) by rw [ey];simp)).1
  have edge (z : Cov W) (l : V) (ne : i ≠ l)
      (ties : win q.val (fun a => z (r a)) = {i,l}) :
      ⟪w l-w i,r l-r i⟫ = 0 := by
    obtain ⟨g,eg⟩ := subface Finset.univ_nonempty q z
    have d : B (r l-r i) (r l-r i) = 0 := by
      obtain ⟨a,u|u⟩ := covered_pair cover g ne (eg.trans ties)
      · have h := flat a
        rw [u.1,u.2] at h
        rw [← neg_sub (r i) (r l),map_neg,map_neg,LinearMap.neg_apply,neg_neg,h]
      · simpa [u.1,u.2] using flat a
    rw [rate] at d
    linarith
  have left := normal_exposes act two ij ik jk hk x ex
  have right := normal_exposes act two ik ij jk.symm hj y ey
  obtain ⟨m,A,pos,bound⟩ := test q two i j k ij ik jk left right
  have un := distinct act hj hi ij.symm
  have vn := distinct act hk hi ik.symm
  have nz := normal_pos (no_third act hi hj hk ij ik jk)
  have ap : 0 < doubleArea (r j-r i) (r k-r i) :=
    mul_pos (norm_pos_iff.mpr un) (norm_pos_iff.mpr nz)
  refine ⟨m / doubleArea (r j-r i) (r k-r i),A,div_pos pos ap,?_⟩
  intro t
  have h := bound t
  rw [flux_add un vn (edge x j ij ex) (edge y k ik ey),← rate] at h
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact h

set_option pp.fullNames true in
#print axioms corner_of_flux
end WinterCells
end
end

/- Source file Formal/Lean/WinterRadial.lean -/
section
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace WinterRadial
set_option maxHeartbeats 650000
variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def D (n : H) := {u : H | 0 ≤ ⟪n,u⟫ ∧ ‖u‖ ≤ 1}

omit [MeasurableSpace H] [BorelSpace H] in
theorem compact (n : H) : IsCompact (D n) := by
  have E : D n = {u | 0 ≤ ⟪n,u⟫} ∩ Metric.closedBall (0:H) 1 := by
    ext x; simp [D,Metric.mem_closedBall]
  rw [E]
  exact (isCompact_closedBall _ _).inter_left
    (isClosed_le continuous_const (continuous_const.inner continuous_id))

/-- The order-zero term h can include an arbitrary finite offset velocity. -/
def residual (ρ h : W → ℝ) (v z x : W) (ε : ℝ) :=
  (-4 * (1 - (‖x-z‖ / ε)^2) * ⟪v,x-z⟫ / ε^2 -
      h x * (1 - (‖x-z‖ / ε)^2)^2) * ρ x

def onSheet (A : H →ₗᵢ[ℝ] W) (n : H) (ρ h : W → ℝ) (v z : W) (ε : ℝ) :=
  ∫ u in ε • D n, residual ρ h v z (z + A u) ε

def profile (A : H →ₗᵢ[ℝ] W) (ρ h : W → ℝ) (v z : W) (ε : ℝ) (u : H) :=
  let x := z + ε • A u
  (-4 * (1 - ‖u‖^2) * ⟪v,A u⟫ - ε * h x * (1 - ‖u‖^2)^2) * ρ x

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem zoom (A : H →ₗᵢ[ℝ] W) (ρ h : W → ℝ) (v z : W) {ε : ℝ} (he : 0 < ε) (u : H) :
    ε * residual ρ h v z (z + A (ε • u)) ε = profile A ρ h v z ε u := by
  simp only [profile,residual,A.map_smul,add_sub_cancel_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos he,A.norm_map,mul_div_cancel_left₀ _ he.ne']
  field_simp

theorem onSheet_scale (A : H →ₗᵢ[ℝ] W) (n : H) (ρ h : W → ℝ) (v z : W)
    {ε : ℝ} (he : 0 < ε) :
    (ε * (ε ^ Module.finrank ℝ H)⁻¹) * onSheet A n ρ h v z ε =
      ∫ u in D n, profile A ρ h v z ε u := by
  have hsc := Measure.setIntegral_comp_smul_of_pos (volume : Measure H)
    (fun u => residual ρ h v z (z+A u) ε) (D n) he
  unfold onSheet
  rw [smul_eq_mul] at hsc
  rw [mul_assoc, ← hsc, ←integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (zoom A ρ h v z he))

theorem radial_limit (A : H →ₗᵢ[ℝ] W) (n : H) {ρ h : W → ℝ} (v z : W)
    (cr : Continuous ρ) (ch : Continuous h) :
    Tendsto (fun ε : ℝ => (ε * (ε ^ Module.finrank ℝ H)⁻¹) * onSheet A n ρ h v z ε)
      (𝓝[>] 0) (𝓝 (∫ u in D n, -ρ z * (4 * (1-‖u‖^2) * ⟪v,A u⟫))) := by
  have ct : Continuous (Function.uncurry (profile A ρ h v z)) := by
  
    change Continuous (fun p : ℝ × H => profile A ρ h v z p.1 p.2)
    unfold profile
    have ca := A.continuous
    fun_prop
  have cc := continuous_parametric_integral_of_continuous (μ:=volume) ct (compact n)
  have he : profile A ρ h v z 0 = fun u => -ρ z * (4 * (1-‖u‖^2) * ⟪v,A u⟫) := by
    funext u; simp [profile]; ring
  have f := (cc.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [he] at f
  apply f.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (onSheet_scale A n ρ h v z (show 0 < ε from hε)).symm

#print axioms compact
#print axioms zoom
#print axioms onSheet_scale
#print axioms radial_limit
end WinterRadial
end
end

/- Source file Formal/Lean/WinterHalfBall.lean -/
section

open MeasureTheory Set Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace WinterHalfBall

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]

/-- The factor left by the derivative of the radial cutoff inside the unit ball. -/
def kernel (v u : H) : ℝ := 4 * (1 - ‖u‖ ^ 2) * ⟪v,u⟫

def half (n : H) : Set H := {u | 0 ≤ ⟪n,u⟫ ∧ ‖u‖ < 1}

def charge (n v : H) : ℝ := ∫ u in half n, kernel v u

omit [FiniteDimensional ℝ H] in
theorem half_measurable (n : H) : MeasurableSet (half n) := by
  have c : Continuous (fun u : H => ⟪n,u⟫) := continuous_const.inner continuous_id
  have a : MeasurableSet {u : H | 0 ≤ ⟪n,u⟫} := measurableSet_le measurable_const c.measurable
  have b : MeasurableSet {u : H | ‖u‖ < 1} := measurableSet_lt continuous_norm.measurable measurable_const
  exact a.inter b

theorem kernel_int (n v : H) : IntegrableOn (kernel v) (half n) := by
  have hc : Continuous (kernel v) := by unfold kernel; fun_prop
  have hi : IntegrableOn (kernel v) (Metric.closedBall (0:H) 1) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  apply hi.mono_set
  intro u hu
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hu.2.le

theorem charge_invariant (R : H ≃ₗᵢ[ℝ] H) (n v : H) :
    charge (R n) (R v) = charge n v := by
  have he : MeasurableEmbedding R := R.toMeasurableEquiv.measurableEmbedding
  have hp : R ⁻¹' half (R n) = half n := by
    ext x
    simp only [half, mem_preimage, mem_ofPred_eq, R.inner_map_map, R.norm_map]
  unfold charge
  rw [← R.measurePreserving.setIntegral_preimage_emb he, hp]
  simp only [kernel, R.inner_map_map, R.norm_map]

theorem charge_tangent (n w : H) (hw : ⟪w,n⟫ = 0) : charge n w = 0 := by
  let R : H ≃ₗᵢ[ℝ] H := (ℝ ∙ w)ᗮ.reflection
  have hr : R n = n := reflection_mem_subspace_eq_self
    (mem_orthogonal_singleton_iff_inner_right.mpr hw)
  have hs : R w = -w := reflection_orthogonalComplement_singleton_eq_neg w
  have he := charge_invariant R n w
  rw [hr, hs] at he
  have hn : charge n (-w) = -charge n w := by
    simp only [charge, kernel, inner_neg_left, mul_neg, integral_neg]
  linarith

theorem charge_normal {n : H} (hn : ‖n‖ = 1) (v : H) :
    charge n v = charge n n * ⟪v,n⟫ := by
  have hw : ⟪v - ⟪v,n⟫ • n, n⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hn]
    ring
  have he := charge_tangent n _ hw
  have heq : kernel (v - ⟪v,n⟫ • n) = fun u => kernel v u - ⟪v,n⟫ * kernel n u := by
    funext u
    simp only [kernel, inner_sub_left, real_inner_smul_left]
    ring
  unfold charge at *
  rw [heq, integral_sub (kernel_int n v) ((kernel_int n n).const_mul _),
    integral_const_mul] at he
  rw [mul_comm]
  exact sub_eq_zero.mp he

theorem charge_pos {n : H} (hn : ‖n‖ = 1) : 0 < charge n n := by
  have hb (u : H) (hu : ‖u‖ < 1) : 0 < 4 * (1 - ‖u‖ ^ 2) := by
    have hu' := mul_pos (sub_pos.mpr hu) (show 0 < 1 + ‖u‖ from by positivity)
    nlinarith
  have hp : 0 ≤ᵐ[volume.restrict (half n)] kernel n := by
    filter_upwards [ae_restrict_mem (half_measurable n)] with u hu
    exact mul_nonneg (hb u hu.2).le hu.1
  let U := {u : H | 0 < ⟪n,u⟫ ∧ ‖u‖ < 1}
  have c : Continuous (fun u : H => ⟪n,u⟫) := continuous_const.inner continuous_id
  have a : IsOpen {u : H | 0 < ⟪n,u⟫} := isOpen_lt continuous_const c
  have b : IsOpen {u : H | ‖u‖ < 1} := isOpen_lt continuous_norm continuous_const
  have ho : IsOpen U := a.inter b
  have hu : U.Nonempty := by
    refine ⟨(1/2:ℝ) • n, ?_⟩
    simp only [U, mem_ofPred_eq, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
      norm_smul, Real.norm_eq_abs]
    norm_num
  have hs : U ⊆ Function.support (kernel n) ∩ half n := by
    intro u h
    exact ⟨(mul_pos (hb u h.2) h.1).ne', h.1.le, h.2⟩
  exact (setIntegral_pos_iff_support_of_nonneg_ae hp (kernel_int n n)).mpr
    ((ho.measure_pos volume hu).trans_le (measure_mono hs))

theorem half_formula (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] :
    ∃ c : ℝ, 0 < c ∧ ∀ n : H, ‖n‖ = 1 → ∀ v : H,
      (∫ u in {u : H | 0 ≤ ⟪n,u⟫ ∧ ‖u‖ < 1}, 4 * (1 - ‖u‖ ^ 2) * ⟪v,u⟫) = c * ⟪v,n⟫ := by
  by_cases h : ∃ w : H, ‖w‖ = 1
  · obtain ⟨w, hw⟩ := h
    refine ⟨charge w w, charge_pos hw, ?_⟩
    intro n hn v
    have he := charge_invariant (ℝ ∙ (n - w))ᗮ.reflection n n
    rw [reflection_sub (hn.trans hw.symm)] at he
    rw [he]
    exact charge_normal hn v
  · exact ⟨1, zero_lt_one, fun n hn => (h ⟨n, hn⟩).elim⟩

theorem full_formula (v : H) :
    (∫ u in {u : H | ‖u‖ < 1}, 4 * (1 - ‖u‖ ^ 2) * ⟪v,u⟫) = 0 := by
  let R : H ≃ₗᵢ[ℝ] H := LinearIsometryEquiv.neg ℝ
  have he : MeasurableEmbedding R := R.toMeasurableEquiv.measurableEmbedding
  let B := {u : H | ‖u‖ < 1}
  have hp : R ⁻¹' B = B := by ext u; simp only [mem_preimage, B, mem_ofPred_eq, R.norm_map]
  have hr := R.measurePreserving.setIntegral_preimage_emb he (kernel v) B
  have hm (x : H) : kernel v (R x) = -kernel v x := by
    change kernel v (-x) = _
    simp only [kernel, norm_neg, inner_neg_right, mul_neg]
  simp only [hp, hm, integral_neg] at hr
  change (∫ u in B, kernel v u) = 0
  linarith

#print axioms charge_pos
#print axioms charge_normal
#print axioms half_formula
#print axioms full_formula
end WinterHalfBall
end
end

/- Source file Formal/Lean/WinterTraceLimit.lean -/
section
open Set MeasureTheory Filter Topology WinterHalfBall WinterCells
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace WinterRadial
set_option maxHeartbeats 650000
variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem closed_charge (n v : H) :
    (∫ u in D n, 4 * (1-‖u‖^2) * ⟪v,u⟫) = charge n v := by
  have E : D n ∩ half n = half n :=
    inter_eq_right.mpr (fun _ hx => ⟨hx.1,hx.2.le⟩)
  change (∫ u in D n, kernel v u) = ∫ u in half n, kernel v u
  have eq : (∫ u in D n, (half n).indicator (kernel v) u) = ∫ u in half n, kernel v u := by
    rw [setIntegral_indicator (half_measurable n),E]
  rw [←eq]
  apply setIntegral_congr_fun (compact n).measurableSet
  intro u hu
  by_cases h : u ∈ half n
  · rw [indicator_of_mem h]
  · have a : ‖u‖ = 1 := hu.2.eq_or_lt.resolve_right (fun l => h ⟨hu.1,l⟩)
    rw [indicator_of_notMem h]
    simp [kernel,a]

def normalCoef (c : ℝ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] : Prop :=
  ∀ n : H, ‖n‖ = 1 → ∀ v : H, charge n v = c * ⟪v,n⟫

theorem limit_charge (A : H →ₗᵢ[ℝ] W) {n : H} (hn : ‖n‖ = 1)
    {ρ h : W → ℝ} (v z : W) (cr : Continuous ρ) (ch : Continuous h)
    {c : ℝ} (hc : normalCoef c H) :
    Tendsto (fun ε : ℝ => (ε * (ε ^ Module.finrank ℝ H)⁻¹) * onSheet A n ρ h v z ε)
      (𝓝[>] 0) (𝓝 (-ρ z * (c * ⟪v,A n⟫))) := by
  obtain ⟨w,hw⟩ := WinterCells.riesz ((innerₗ W v).comp A.toLinearMap)
  have e (u : H) : ⟪v,A u⟫ = ⟪w,u⟫ := (hw u).trans (real_inner_comm _ _)
  have d := radial_limit A n v z cr ch
  simp_rw [e] at d
  rw [integral_const_mul,closed_charge,hc n hn w] at d
  rw [e]
  exact d

/-- Weak stationarity in a shrinking ball for just the two incident sheets.
The offsets h₁ and h₂ need not be centred. -/
theorem cancel {A B : H →ₗᵢ[ℝ] W} {n m : H} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1)
    {ρ h g : W → ℝ} (v w z : W) (cr : Continuous ρ) (pr : 0 < ρ z)
    (ch : Continuous h) (cg : Continuous g) (a b : ℝ)
    (weak : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        onSheet A n ρ h v z ε / a + onSheet B m ρ g w z ε / b = 0) :
    ⟪v,A n⟫ / a + ⟪w,B m⟫ / b = 0 := by
  obtain ⟨c,cp,hc⟩ := half_formula H
  have e : normalCoef c H := hc
  have f := ((limit_charge A hn v z cr ch e).div_const a).add
    ((limit_charge B hm w z cr cg e).div_const b)
  have g0 : -ρ z * (c * ⟪v,A n⟫) / a + -ρ z * (c * ⟪w,B m⟫) / b = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq f tendsto_const_nhds
    filter_upwards [weak] with ε he
    simp only [mul_div_assoc, ←mul_add, he, mul_zero]
  have z0 : (-ρ z*c)*(⟪v,A n⟫ / a + ⟪w,B m⟫ / b) = 0 := by
    rw [←g0]; ring
  exact (mul_eq_zero.mp z0).resolve_left (mul_ne_zero (neg_ne_zero.mpr pr.ne') cp.ne')

#print axioms closed_charge
#print axioms limit_charge
#print axioms cancel
end WinterRadial
end
end

/- Source file Formal/Lean/WinterSector.lean -/
section

/-!
Physical localization at a junction. After a sufficiently small displacement,
the scores outside the exposed face cannot win. In a two-face the sector
of a single label has exactly two bounding sheets. All other tied labels
at that vertex require a displacement along the junction itself.
-/
open Set WinterFaces WinterNormals Classical Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCells
set_option maxHeartbeats 850000

variable {V W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable [FiniteDimensional ℝ W] {r : V → W} {b : V → ℝ}

section Localization
variable [Fintype V] [Nonempty V]

theorem local_scores (q : Face Finset.univ r b) :
    ∃ x : W, ∀ᶠ z in 𝓝 (0 : W),
      win Finset.univ (fun i => ⟪r i,x+z⟫ + b i) =
      win q.val (fun i => ⟪r i,z⟫) := by
  obtain ⟨d,hd⟩ := q.property
  obtain ⟨x,hx⟩ := riesz d
  let G (i : V) (z : W) := ⟪r i,x+z⟫ + b i
  have cz (i) : Tendsto (G i) (𝓝 0) (𝓝 (score r b d i)) := by
    have hc : Continuous (G i) :=
      (continuous_const.inner (continuous_const.add continuous_id)).add continuous_const
    simpa [G,score,hx] using (hc.continuousAt (x := 0)).tendsto
  have strict : ∀ᶠ z in 𝓝 (0 : W), ∀ i ∈ q.val, ∀ j : V, j ∉ q.val → G j z < G i z := by
    apply (eventually_all_finset q.val).mpr
    intro i hi
    apply eventually_all.mpr
    intro j
    by_cases hj : j ∈ q.val
    · exact Eventually.of_forall (fun _ n => (n hj).elim)
    · rw [← hd] at hi hj
      have l := lt_of_le_of_ne ((wins.mp hi).2 j (Finset.mem_univ _))
        (fun e => hj ((tied_iff hi).mpr ⟨Finset.mem_univ _,e⟩))
      exact ((cz j).eventually_lt (cz i) l).mono fun _ q _ => q
  refine ⟨x,strict.mono ?_⟩
  intro z h
  have base (i) (hi : i ∈ q.val) (j) (hj : j ∈ q.val) :
      G j z ≤ G i z ↔ ⟪r j,z⟫ ≤ ⟪r i,z⟫ := by
    rw [← hd] at hi hj
    have a := tied hi hj
    simp only [score,hx] at a
    simp only [G,inner_add_right]
    constructor <;> intro u <;> linarith
  ext i
  change i ∈ win Finset.univ (fun a => G a z) ↔ _
  rw [wins,wins]
  constructor
  · intro best
    have m : i ∈ q.val := by
      by_contra n
      obtain ⟨j,hj⟩ := face_nonempty Finset.univ_nonempty q
      exact (h j hj i n).not_ge (best.2 j (Finset.mem_univ _))
    exact ⟨m,fun j hj => (base i m j hj).mp (best.2 j (Finset.mem_univ _))⟩
  · intro best
    refine ⟨Finset.mem_univ _,?_⟩
    intro j _
    by_cases hj : j ∈ q.val
    · exact (base i best.1 j hj).mpr (best.2 j hj)
    · exact (h i best.1 j hj).le

set_option pp.fullNames true in
#print axioms local_scores
end Localization

variable {s : Finset V} {i j k : V} {x y : Cov W}

omit [FiniteDimensional ℝ W] in
theorem pair_order (_ij : i ≠ j) (ex : win s (fun a => x (r a)) = {i,j}) :
    i ∈ s ∧ j ∈ s ∧ x (r j-r i) = 0 ∧
    ∀ a ∈ s, a ≠ i → a ≠ j → x (r a-r i) < 0 := by
  have xi : i ∈ win s (fun a => x (r a)) := by rw [ex];simp
  have xj : j ∈ win s (fun a => x (r a)) := by rw [ex];simp
  refine ⟨(wins.mp xi).1,(wins.mp xj).1,?_,?_⟩
  · rw [map_sub,sub_eq_zero]
    exact tied (g:=fun a => x (r a)) xj xi
  intro a ha ai aj
  have n : a ∉ win s (fun a => x (r a)) := by rw [ex];simp [ai,aj]
  rw [map_sub,sub_neg]
  exact lt_of_le_of_ne ((wins.mp xi).2 a ha)
    (fun e => n ((tied_iff xi).mpr ⟨ha,e⟩))

theorem inside_sector (live : Exposed s r) (two : Module.finrank ℝ (plane r s) = 2)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ex : win s (fun a => x (r a)) = {i,j}) (ey : win s (fun a => y (r a)) = {i,k})
    (l : V) (hl : l ∈ s) (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ a • (r j-r i) + c • (r k-r i) = r l-r i := by
  obtain ⟨hi,hj,xu,xneg⟩ := pair_order ij ex
  obtain ⟨_,hk,yv,yneg⟩ := pair_order ik ey
  have eq := spans_pair (chord r hj hi) (chord r hk hi) (distinct live hj hi ij.symm)
    (no_third live hi hj hk ij ik jk) two
  have m := chord r hl hi
  rw [eq] at m
  obtain ⟨a,c,h⟩ := Submodule.mem_span_pair.mp m
  refine ⟨a,c,?_,?_,h⟩
  · have d := yneg l hl li lk
    rw [← h,map_add,map_smul,map_smul,yv,smul_zero,add_zero,smul_eq_mul] at d
    by_contra! n
    exact d.not_ge (mul_nonneg_of_nonpos_of_nonpos n (yneg j hj ij.symm jk).le)
  · have d := xneg l hl li lj
    rw [← h,map_add,map_smul,map_smul,xu,smul_zero,zero_add,smul_eq_mul] at d
    by_contra! n
    exact d.not_ge (mul_nonneg_of_nonpos_of_nonpos n (xneg k hk ik.symm jk.symm).le)
set_option pp.fullNames true in
#print axioms inside_sector

/-- The two inequalities define the whole sector. If both turn into
equalities, the entire junction ties. Otherwise only the corresponding
incident edges can be active. -/
theorem sector (live : Exposed s r) (two : Module.finrank ℝ (plane r s) = 2)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ex : win s (fun a => x (r a)) = {i,j}) (ey : win s (fun a => y (r a)) = {i,k})
    (z : W) :
    let U := ⟪r j-r i,z⟫
    let T := ⟪r k-r i,z⟫
    let S := win s (fun a => ⟪r a,z⟫)
    (i ∈ S ↔ U ≤ 0 ∧ T ≤ 0) ∧
    (i ∈ S → ∀ l, l ∈ S ↔ l ∈ s ∧ (l = i ∨ (l = j ∧ U = 0) ∨
       (l = k ∧ T = 0) ∨ (U = 0 ∧ T = 0))) := by
  intro U T S
  have ⟨hi,hj,_⟩ := pair_order ij ex
  have hk := (pair_order ik ey).2.1
  have lin (l) (hl : l ∈ s) (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) :
      ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ⟪r l,z⟫ - ⟪r i,z⟫ = a*U + c*T := by
    obtain ⟨a,c,ap,cp,h⟩ := inside_sector live two ij ik jk ex ey l hl li lj lk
    exact ⟨a,c,ap,cp,by rw [← inner_sub_left,← h,inner_add_left,real_inner_smul_left,
      real_inner_smul_left]⟩
  have iff' : i ∈ S ↔ U ≤ 0 ∧ T ≤ 0 := by
    constructor
    · intro w
      exact ⟨by unfold U; rw [inner_sub_left,sub_nonpos]; exact (wins.mp w).2 j hj,
        by unfold T; rw [inner_sub_left,sub_nonpos]; exact (wins.mp w).2 k hk⟩
    · rintro ⟨u,t⟩
      refine wins.mpr ⟨hi,fun l hl => ?_⟩
      by_cases li : l = i
      · rw [li]
      by_cases lj : l = j
      · rw [lj]; unfold U at u; rwa [inner_sub_left,sub_nonpos] at u
      by_cases lk : l = k
      · rw [lk]; unfold T at t; rwa [inner_sub_left,sub_nonpos] at t
      obtain ⟨a,c,ap,cp,h⟩ := lin l hl li lj lk
      apply sub_nonpos.mp
      rw [h]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ap.le u)
        (mul_nonpos_of_nonneg_of_nonpos cp.le t)
  refine ⟨iff',?_⟩
  intro w l
  obtain ⟨u,t⟩ := iff'.mp w
  rw [tied_iff w]
  apply and_congr_right
  intro hl
  have ju : ⟪r j,z⟫ = ⟪r i,z⟫ ↔ U = 0 := by unfold U;rw [inner_sub_left,sub_eq_zero]
  have kt : ⟪r k,z⟫ = ⟪r i,z⟫ ↔ T = 0 := by unfold T;rw [inner_sub_left,sub_eq_zero]
  by_cases li : l = i
  · simp [li]
  by_cases lj : l = j
  · rw [lj,ju]; tauto
  by_cases lk : l = k
  · rw [lk,kt]; tauto
  obtain ⟨a,c,ap,cp,h⟩ := lin l hl li lj lk
  have au := mul_nonpos_of_nonneg_of_nonpos ap.le u
  have ct := mul_nonpos_of_nonneg_of_nonpos cp.le t
  simp only [li,lj,lk,false_and,false_or]
  rw [← sub_eq_zero,h]
  constructor
  · intro zero
    have e₁ : a*U = 0 := by linarith
    have e₂ : c*T = 0 := by linarith
    exact ⟨(mul_eq_zero.mp e₁).resolve_left ap.ne',(mul_eq_zero.mp e₂).resolve_left cp.ne'⟩
  · rintro ⟨e₁,e₂⟩
    rw [e₁,e₂,mul_zero,mul_zero,add_zero]

/-- At one center of the junction the two-sheet description is valid
on a whole neighborhood, not just on a fixed radial segment. -/
theorem actual_sector [Fintype V] [Nonempty V] (active : Live Finset.univ r b)
    (q : Face Finset.univ r b) (two : dim q = 2)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ex : win q.val (fun a => x (r a)) = {i,j}) (ey : win q.val (fun a => y (r a)) = {i,k}) :
    ∃ c : W, ∀ᶠ z in 𝓝 (0 : W),
      let U := ⟪r j-r i,z⟫
      let T := ⟪r k-r i,z⟫
      let S := win Finset.univ (fun a => ⟪r a,c+z⟫ + b a)
      (i ∈ S ↔ U ≤ 0 ∧ T ≤ 0) ∧
      (i ∈ S → ∀ l, l ∈ S ↔ l ∈ q.val ∧ (l = i ∨ (l = j ∧ U = 0) ∨
         (l = k ∧ T = 0) ∨ (U = 0 ∧ T = 0))) := by
  obtain ⟨c,h⟩ := local_scores q
  refine ⟨c,h.mono ?_⟩
  intro z hz
  rw [hz]
  exact sector (exposed active q) two ij ik jk ex ey z

set_option pp.fullNames true in
#print axioms sector
set_option pp.fullNames true in
#print axioms actual_sector
end WinterCells
end
end
