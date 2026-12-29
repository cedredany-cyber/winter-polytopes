module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group11
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Formal.Lean.WinterWedge
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/- Source file Formal/Lean/WinterHalfSheets.lean -/
section

/-!
The local geometry of a multiple junction for finite affine scores.
In displacement coordinates the strict two-winner loci in a common
ball are exactly the two open half-hyperplanes. The sign of each
conormal is outward, consistent with the physical flux convention.
-/

open Filter Topology WinterNormals
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCells
set_option maxHeartbeats 850000

variable {V W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def unitConormal (u v : W) := ‖conormal u v‖⁻¹ • conormal u v

def strictPair (r : V → W) (b : V → ℝ) (i j : V) (x : W) : Prop :=
  ⟪r i,x⟫ + b i = ⟪r j,x⟫ + b j ∧
  ∀ l, l ≠ i → l ≠ j → ⟪r l,x⟫ + b l < ⟪r i,x⟫ + b i

theorem unitConormal_norm {u v : W} (h : conormal u v ≠ 0) :
    ‖unitConormal u v‖ = 1 := by
  rw [unitConormal,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem unitConormal_orth {u v : W} (h : u ≠ 0) :
    ⟪unitConormal u v,u⟫ = 0 := by
  rw [unitConormal,real_inner_smul_left,normal_orth h,mul_zero]

theorem sheetFlux_eq_unit (u v w : W) :
    sheetFlux u v w = ⟪w,unitConormal u v⟫ / ‖u‖ := by
  rw [sheetFlux,doubleArea,unitConormal,real_inner_smul_right,
    div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem unitConormal_neg {u v z : W} (hn : conormal u v ≠ 0) (hz : ⟪u,z⟫ = 0) :
    ⟪unitConormal u v,z⟫ < 0 ↔ ⟪v,z⟫ < 0 := by
  have p := inv_pos.mpr (norm_pos_iff.mpr hn)
  have e : ⟪conormal u v,z⟫ = ⟪v,z⟫ := by
    rw [conormal,inner_sub_left,real_inner_smul_left,hz,mul_zero,sub_zero]
  rw [unitConormal,real_inner_smul_left,e]
  simpa only [mul_zero] using (mul_lt_mul_iff_right₀ p (b := ⟪v,z⟫) (c := 0))

theorem unitConormal_nonpos {u v z : W} (hn : conormal u v ≠ 0) (hz : ⟪u,z⟫ = 0) :
    ⟪unitConormal u v,z⟫ ≤ 0 ↔ ⟪v,z⟫ ≤ 0 := by
  have p := inv_pos.mpr (norm_pos_iff.mpr hn)
  have e : ⟪conormal u v,z⟫ = ⟪v,z⟫ := by
    rw [conormal,inner_sub_left,real_inner_smul_left,hz,mul_zero,sub_zero]
  rw [unitConormal,real_inner_smul_left,e]
  simpa only [mul_zero] using (mul_le_mul_iff_right₀ p (b := ⟪v,z⟫) (c := 0))

theorem strictPair_comm {r : V → W} {b : V → ℝ} {i j : V} {x : W} :
    strictPair r b i j x ↔ strictPair r b j i x := by
  constructor
  · rintro ⟨eq,h⟩
    exact ⟨eq.symm,fun l lj li => (h l li lj).trans_eq eq⟩
  · rintro ⟨eq,h⟩
    exact ⟨eq.symm,fun l li lj => (h l lj li).trans_eq eq⟩

/-- Characterization independent of an ordering on the labels. -/
theorem strictPair_iff [Fintype V] {r : V → W} {b : V → ℝ} {i j : V} {x : W} :
    strictPair r b i j x ↔ i ∈ win Finset.univ (fun l => ⟪r l,x⟫ + b l) ∧
       j ∈ win Finset.univ (fun l => ⟪r l,x⟫ + b l) ∧
       ∀ l ∈ win Finset.univ (fun l => ⟪r l,x⟫ + b l), l = i ∨ l = j := by
  let S := win Finset.univ (fun l => ⟪r l,x⟫ + b l)
  constructor
  · rintro ⟨eq,h⟩
    have hi : i ∈ S := by
      refine wins.mpr ⟨Finset.mem_univ _,fun l _ => ?_⟩
      by_cases li : l = i
      · rw [li]
      by_cases lj : l = j
      · rw [lj]; exact eq.ge
      exact (h l li lj).le
    refine ⟨hi,(tied_iff hi).mpr ⟨Finset.mem_univ _,eq.symm⟩,?_⟩
    intro l hl
    by_contra! h'
    exact (h l h'.1 h'.2).ne (tied hl hi)
  · rintro ⟨hi,hj,h⟩
    refine ⟨tied hi hj,?_⟩
    intro l li lj
    refine lt_of_le_of_ne ((wins.mp hi).2 l (Finset.mem_univ _)) ?_
    intro eq
    exact (h l ((tied_iff hi).mpr ⟨Finset.mem_univ _,eq⟩)).elim li lj

/-- The pair and sector lemmas use the same fixed orientation for both
labels. The second version follows by swapping the incoming directions. -/
private theorem pair_sector [Fintype V] {r : V → W} {b : V → ℝ} {i j k : V} {x : W}
    {s : Finset V} {U T : ℝ} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (hj : j ∈ s) (hk : k ∈ s)
    (h : let S := win Finset.univ (fun a => ⟪r a,x⟫ + b a)
         (i ∈ S ↔ U ≤ 0 ∧ T ≤ 0) ∧
         (i ∈ S → ∀ l, l ∈ S ↔ l ∈ s ∧ (l = i ∨ (l = j ∧ U = 0) ∨
           (l = k ∧ T = 0) ∨ (U = 0 ∧ T = 0)))) :
    strictPair r b i j x ↔ U = 0 ∧ T < 0 := by
  rw [strictPair_iff]
  constructor
  · rintro ⟨hi,hj',only⟩
    have v := ((h.2 hi j).mp hj').2
    have u : U = 0 := by tauto
    refine ⟨u,lt_of_le_of_ne (h.1.mp hi).2 ?_⟩
    intro t
    have hk' := (h.2 hi k).mpr ⟨hk,Or.inr (Or.inr (Or.inl ⟨rfl,t⟩))⟩
    exact (only k hk').elim ik.symm jk.symm
  · rintro ⟨u,t⟩
    have hi := h.1.mpr ⟨u.le,t.le⟩
    refine ⟨hi,(h.2 hi j).mpr ⟨hj,Or.inr (Or.inl ⟨rfl,u⟩)⟩,?_⟩
    intro l hl
    rcases ((h.2 hi l).mp hl).2 with a|a|a|a
    · exact Or.inl a
    · exact Or.inr a.1
    · exact (t.ne a.2).elim
    · exact (t.ne a.2).elim

set_option pp.fullNames true in
#print axioms WinterCells.sheetFlux_eq_unit
set_option pp.fullNames true in
#print axioms WinterCells.strictPair_iff

/-- All data refer to a single center c and the same open ball. -/
structure HalfSheets (r : V → W) (b : V → ℝ) (i j k : V) (c : W) (δ : ℝ) : Prop where
  nonzeroLeft : r j-r i ≠ 0
  nonzeroRight : r k-r i ≠ 0
  unitLeft : ‖unitConormal (r j-r i) (r k-r i)‖ = 1
  unitRight : ‖unitConormal (r k-r i) (r j-r i)‖ = 1
  orthLeft : ⟪unitConormal (r j-r i) (r k-r i),r j-r i⟫ = 0
  orthRight : ⟪unitConormal (r k-r i) (r j-r i),r k-r i⟫ = 0
  left : ∀ z : W, ‖z‖ < δ → (strictPair r b i j (c+z) ↔
    ⟪r j-r i,z⟫ = 0 ∧ ⟪unitConormal (r j-r i) (r k-r i),z⟫ < 0)
  right : ∀ z : W, ‖z‖ < δ → (strictPair r b i k (c+z) ↔
    ⟪r k-r i,z⟫ = 0 ∧ ⟪unitConormal (r k-r i) (r j-r i),z⟫ < 0)
  other : ∀ l, l ≠ i → l ≠ j → l ≠ k → ∀ z : W, ‖z‖ < δ → ¬strictPair r b i l (c+z)
  centerLeft : ⟪r i,c⟫ + b i = ⟪r j,c⟫ + b j
  centerRight : ⟪r i,c⟫ + b i = ⟪r k,c⟫ + b k
  centerMax : ∀ l, ⟪r l,c⟫ + b l ≤ ⟪r i,c⟫ + b i

variable {r : V → W} {b : V → ℝ} {i j k : V} {c : W} {δ : ℝ}

theorem HalfSheets.leftAt (h : HalfSheets r b i j k c δ) {x : W} (hx : ‖x-c‖ < δ) :
    strictPair r b i j x ↔ ⟪r j-r i,x-c⟫ = 0 ∧
      ⟪unitConormal (r j-r i) (r k-r i),x-c⟫ < 0 := by
  simpa only [add_sub_cancel] using h.left (x-c) hx

theorem HalfSheets.rightAt (h : HalfSheets r b i j k c δ) {x : W} (hx : ‖x-c‖ < δ) :
    strictPair r b i k x ↔ ⟪r k-r i,x-c⟫ = 0 ∧
      ⟪unitConormal (r k-r i) (r j-r i),x-c⟫ < 0 := by
  simpa only [add_sub_cancel] using h.right (x-c) hx

theorem HalfSheets.otherAt (h : HalfSheets r b i j k c δ)
    {l : V} (li : l ≠ i) (lj : l ≠ j) (lk : l ≠ k) {x : W} (hx : ‖x-c‖ < δ) :
    ¬strictPair r b i l x := by
  simpa only [add_sub_cancel] using h.other l li lj lk (x-c) hx

open scoped Classical
variable [Fintype V] [Nonempty V] [FiniteDimensional ℝ W]

theorem halfSheets (live : Live Finset.univ r b) (q : Face Finset.univ r b) (two : dim q = 2)
    (i j k : V) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (left : win q.val (fun a => -⟪conormal (r j-r i) (r k-r i),r a⟫) = {i,j})
    (right : win q.val (fun a => -⟪conormal (r k-r i) (r j-r i),r a⟫) = {i,k}) :
    ∃ (c : W) (δ : ℝ), 0 < δ ∧ HalfSheets r b i j k c δ := by
  let u := r j-r i
  let v := r k-r i
  let x := -(innerₗ W (conormal u v))
  let y := -(innerₗ W (conormal v u))
  have ex : win q.val (fun a => x (r a)) = {i,j} := left
  have ey : win q.val (fun a => y (r a)) = {i,k} := right
  obtain ⟨hi,hj,_⟩ := pair_order ij ex
  have hk := (pair_order ik ey).2.1
  have live' := exposed live q
  have un := distinct live' hj hi ij.symm
  have vn := distinct live' hk hi ik.symm
  have nl := normal_pos (no_third live' hi hj hk ij ik jk)
  have nr := normal_pos (no_third live' hi hk hj ik ij jk.symm)
  obtain ⟨c,hc⟩ := actual_sector live q two ij ik jk ex ey
  obtain ⟨δ,p,h⟩ := Metric.eventually_nhds_iff.mp hc
  have atZero := h (y := 0) (by simpa using p)
  simp only [inner_zero_right,add_zero] at atZero
  have ci := atZero.1.mpr ⟨le_rfl,le_rfl⟩
  have cj := (atZero.2 ci j).mpr ⟨hj,Or.inr (Or.inl ⟨rfl,trivial⟩)⟩
  have ck := (atZero.2 ci k).mpr ⟨hk,Or.inr (Or.inr (Or.inl ⟨rfl,trivial⟩))⟩
  refine ⟨c,δ,p,un,vn,unitConormal_norm nl,unitConormal_norm nr,
    unitConormal_orth un,unitConormal_orth vn,?_,?_,?_,tied ci cj,tied ci ck,
    fun l => (wins.mp ci).2 l (Finset.mem_univ _)⟩
  · intro z hz
    have hz' := h (y:=z) (by simpa using hz)
    rw [pair_sector ij ik jk hj hk hz']
    exact and_congr_right (fun e => (unitConormal_neg nl e).symm)
  · intro z hz
    have hz' := h (y:=z) (by simpa using hz)
    refine Iff.trans
      (pair_sector (U:=⟪v,z⟫) (T:=⟪u,z⟫) ik ij jk.symm hk hj ?_)
      (and_congr_right (fun e => (unitConormal_neg nr e).symm))
    refine ⟨hz'.1.trans and_comm,?_⟩
    intro w l
    rw [hz'.2 w l]
    rw [and_comm (a := ⟪r k-r i,z⟫ = 0) (b := ⟪r j-r i,z⟫ = 0)]
    exact and_congr_right (fun _ => or_congr_right or_left_comm)
  · intro l li lj lk z hz pair
    have a := h (y:=z) (by simpa using hz)
    obtain ⟨wi,wl,only⟩ := strictPair_iff.mp pair
    have t := ((a.2 wi l).mp wl).2
    have zero : ⟪r j-r i,z⟫ = 0 := by
      rcases t with a|a|a|a
      · exact (li a).elim
      · exact (lj a.1).elim
      · exact (lk a.1).elim
      · exact a.1
    have wj := (a.2 wi j).mpr ⟨hj,Or.inr (Or.inl ⟨rfl,zero⟩)⟩
    exact (only j wj).elim ij.symm lj.symm

set_option pp.fullNames true in
#print axioms WinterCells.halfSheets
end WinterCells


end
end

/- Source file Formal/Lean/WinterChartIso.lean -/
section

/-!
Choose Euclidean coordinates on a hyperplane. The parameter normal
points into the sheet, opposite to the geometric outward conormal.
-/

open Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCells

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]

theorem chartIso (u N : W) (hu : u ≠ 0) (hn : ‖N‖ = 1) (ho : ⟪N,u⟫ = 0) :
    ∃ (A : EuclideanSpace ℝ (Fin (Module.finrank ℝ W - 1)) →ₗᵢ[ℝ] W)
      (n : EuclideanSpace ℝ (Fin (Module.finrank ℝ W - 1))),
      ‖n‖ = 1 ∧ A n = -N ∧ ∀ x : W, (∃ y, A y = x) ↔ ⟪u,x⟫ = 0 := by
  let S := (ℝ ∙ u)ᗮ
  have dim : Module.finrank ℝ S = Module.finrank ℝ W - 1 := by
    have e := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hu] at e
    rw [← e,Nat.add_sub_cancel_left]
  let B := ((stdOrthonormalBasis ℝ S).reindex (finCongr dim)).repr
  let A := S.subtypeₗᵢ.comp B.symm.toLinearIsometry
  have ran (x : W) : (∃ y, A y = x) ↔ ⟪u,x⟫ = 0 := by
    constructor
    · rintro ⟨y,rfl⟩
      exact mem_orthogonal_singleton_iff_inner_right.mp (B.symm y).property
    · intro hx
      let z : S := ⟨x,mem_orthogonal_singleton_iff_inner_right.mpr hx⟩
      refine ⟨B z,?_⟩
      change ((B.symm (B z) : S) : W) = x
      rw [B.symm_apply_apply]
  obtain ⟨n,h⟩ := (ran (-N)).mpr (by rw [inner_neg_right,real_inner_comm,ho,neg_zero])
  refine ⟨A,n,?_,h,ran⟩
  rw [← A.norm_map n,h,norm_neg,hn]

set_option pp.fullNames true in
#print axioms WinterCells.chartIso
end WinterCells
end
end

/- Source file Formal/Lean/WinterPatch.lean -/
section
open Set MeasureTheory Filter Topology WinterCells
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace WinterRadial
set_option maxHeartbeats 650000
variable {H W V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem rim {n : H} (hn : ‖n‖ = 1) :
    ∀ᵐ u : H ∂volume, ⟪n,u⟫ ≠ 0 := by
  let S := LinearMap.ker (innerₗ H n)
  have ne : S ≠ ⊤ := by
    intro ht
    have hu : n ∈ S := ht.symm ▸ (Submodule.mem_top : n ∈ (⊤ : Submodule ℝ H))
    have no : ⟪n,n⟫ = 0 := hu
    rw [real_inner_self_eq_norm_sq,hn] at no
    norm_num at no
  rw [ae_iff]
  simp only [ne_eq,not_not]
  exact Measure.addHaar_submodule (volume : Measure H) S ne

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem scale_D (n u : H) {ε : ℝ} (he : 0 < ε) :
    u ∈ ε • D n ↔ 0 ≤ ⟪n,u⟫ ∧ ‖u‖ ≤ ε := by
  rw [Set.mem_smul_set]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos he]
    exact ⟨mul_nonneg he.le hy.1,mul_le_of_le_one_right he.le hy.2⟩
  · rintro ⟨a,b⟩
    refine ⟨ε⁻¹ • u,⟨?_,?_⟩,smul_inv_smul₀ he.ne' _⟩
    · rw [real_inner_smul_right]; exact mul_nonneg (inv_nonneg.mpr he.le) a
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he)]
      exact (inv_mul_le_iff₀ he).mpr (by simpa)

variable {r : V → W} {b : V → ℝ} {i j : V} {c N : W} {δ : ℝ}

theorem domain_zoom (A : H →ₗᵢ[ℝ] W) {n : H} (hn : ‖n‖ = 1) (an : A n = -N)
    (orth : ∀ u, ⟪r j - r i,A u⟫ = 0)
    (loc : ∀ z : W, ‖z‖ < δ → (strictPair r b i j (c+z) ↔
      ⟪r j-r i,z⟫ = 0 ∧ ⟪N,z⟫ < 0))
    {ε : ℝ} (he : 0 < ε) (le : ε < δ) :
    {u : H | strictPair r b i j (c + A u) ∧ ‖u‖ ≤ ε} =ᵐ[volume] (ε • D n : Set H) := by
  filter_upwards [rim hn] with u hu
  rw [scale_D n u he]
  by_cases sm : ‖u‖ ≤ ε
  · have h : ‖A u‖ < δ := by rw [A.norm_map]; exact sm.trans_lt le
    have ne := A.inner_map_map n u
    rw [an,inner_neg_left] at ne
    rw [loc _ h,orth, and_iff_right rfl, and_iff_left sm, and_iff_left sm]
    constructor <;> intro H1 <;> rcases lt_or_gt_of_ne hu with p|p <;> linarith
  · simp only [sm,and_false]

#print axioms rim
#print axioms scale_D
#print axioms domain_zoom
end WinterRadial
end
end

/- Source file Formal/Lean/WinterBump.lean -/
section

open Set Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace WinterBump

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The squared positive part has zero derivative at the joining point. -/
def sqpos (t : ℝ) : ℝ := (max t 0)^2

theorem sqpos_deriv (t : ℝ) : HasDerivAt sqpos (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with hn|hz|hp
  · rw [max_eq_right hn.le, mul_zero]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hn] with y hy
    simp [sqpos, max_eq_right (show y < 0 from hy).le]
  · subst t
    rw [hasDerivAt_iff_tendsto_slope]
    have hs : slope sqpos 0 = fun y => max y 0 := by
      funext y
      simp only [slope_def_field, sqpos, max_self, zero_pow (by decide : 2 ≠ 0), sub_zero]
      rcases le_or_gt y 0 with hn|hp
      · simp [max_eq_right hn]
      · rw [max_eq_left hp.le]
        field_simp
    rw [hs, max_self, mul_zero]
    have hc : Continuous (fun y : ℝ => max y 0) := continuous_id.max continuous_const
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  · rw [max_eq_left hp.le]
    have h : HasDerivAt (fun y : ℝ => y^2) (2 * t) t := by
      simpa using (hasDerivAt_id' t).fun_pow 2
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hp] with y hy
    simp [sqpos, max_eq_left (show 0 < y from hy).le]

theorem sqpos_smooth : ContDiff ℝ 1 sqpos := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (sqpos_deriv t).differentiableAt, ?_⟩
  have he : deriv sqpos = fun t => 2 * max t 0 := funext fun t => (sqpos_deriv t).deriv
  rw [he]
  exact continuous_const.mul (continuous_id.max continuous_const)

/-- Contracted radial test with a quadratic zero at the boundary. -/
def bump (z : W) (ε : ℝ) (x : W) : ℝ := (max (1 - (‖x-z‖ / ε)^2) 0)^2

theorem smooth (z : W) {ε : ℝ} (_he : 0 < ε) : ContDiff ℝ 1 (bump z ε) := by
  have h : ContDiff ℝ 1 (fun x : W => 1 - ‖x-z‖^2 / ε^2) :=
    contDiff_const.sub (((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _)
  have he : bump z ε = sqpos ∘ (fun x : W => 1 - ‖x-z‖^2 / ε^2) := by
    funext x
    simp only [bump, sqpos, Function.comp_apply, div_pow]
  rw [he]
  exact sqpos_smooth.comp h

theorem gradient (z x v : W) {ε : ℝ} (_he : 0 < ε) :
    fderiv ℝ (bump z ε) x v =
      -4 * max (1 - (‖x-z‖ / ε)^2) 0 * ⟪v,x-z⟫ / ε^2 := by
  have h := ((((hasFDerivAt_id (𝕜 := ℝ) x).sub_const z).norm_sq).const_mul
    (ε^2)⁻¹).const_sub 1
  have D := (sqpos_deriv _).comp_hasFDerivAt x h
  have he : bump z ε = sqpos ∘ (fun y : W => 1 - (ε^2)⁻¹ * ‖id y-z‖^2) := by
    funext y
    simp only [bump, sqpos, Function.comp_apply, div_pow, id_eq]
    rw [div_eq_inv_mul]
  rw [he, D.fderiv, div_pow]
  simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    innerSL_apply_apply, smul_eq_mul, two_smul, add_apply, id_eq, real_inner_comm (x-z) v,
    div_eq_inv_mul]
  ring

omit [InnerProductSpace ℝ W] in
theorem clip_inside (z x : W) {ε : ℝ} (he : 0 < ε) (h : ‖x-z‖ < ε) :
    max (1 - (‖x-z‖ / ε)^2) 0 = 1 - (‖x-z‖ / ε)^2 := by
  apply max_eq_left
  apply sub_nonneg.mpr
  have hn := (div_lt_one he).mpr h
  exact ((sq_lt_one_iff_abs_lt_one _).mpr
    (by rw [abs_of_nonneg (div_nonneg (norm_nonneg _) he.le)]; exact hn)).le

omit [InnerProductSpace ℝ W] in
theorem clip_outside (z x : W) {ε : ℝ} (he : 0 < ε) (h : ε ≤ ‖x-z‖) :
    max (1 - (‖x-z‖ / ε)^2) 0 = 0 := by
  apply max_eq_right
  have hh := (one_le_div he).mpr h
  exact sub_nonpos.mpr (one_le_pow₀ hh)

omit [InnerProductSpace ℝ W] in
theorem bump_inside (z x : W) {ε : ℝ} (he : 0 < ε) (h : ‖x-z‖ < ε) :
    bump z ε x = (1 - (‖x-z‖ / ε)^2)^2 := by rw [bump, clip_inside z x he h]

omit [InnerProductSpace ℝ W] in
theorem bump_outside (z x : W) {ε : ℝ} (he : 0 < ε) (h : ε ≤ ‖x-z‖) :
    bump z ε x = 0 := by simp [bump, clip_outside z x he h]

theorem compact [FiniteDimensional ℝ W] (z : W) {ε : ℝ} (he : 0 < ε) :
    HasCompactSupport (bump z ε) := by
  apply HasCompactSupport.intro (isCompact_closedBall z ε)
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  exact bump_outside z x he (not_le.mp hx).le

theorem gradient_inside (z x v : W) {ε : ℝ} (he : 0 < ε) (h : ‖x-z‖ < ε) :
    fderiv ℝ (bump z ε) x v = -4 * (1 - (‖x-z‖ / ε)^2) * ⟪v,x-z⟫ / ε^2 := by
  rw [gradient z x v he, clip_inside z x he h]

theorem gradient_outside (z x v : W) {ε : ℝ} (he : 0 < ε) (h : ε ≤ ‖x-z‖) :
    fderiv ℝ (bump z ε) x v = 0 := by
  rw [gradient z x v he, clip_outside z x he h, mul_zero, zero_mul, zero_div]

theorem gradient_scaled (z u v : W) {ε : ℝ} (he : 0 < ε) (h : ‖u‖ < 1) :
    fderiv ℝ (bump z ε) (z + ε • u) v = -(4 * (1 - ‖u‖^2) * ⟪v,u⟫) / ε := by
  have hx : ‖z + ε • u - z‖ < ε := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos he]
    exact mul_lt_of_lt_one_right he h
  rw [gradient_inside z _ v he hx, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos he, real_inner_smul_right]
  field_simp

#print axioms sqpos_deriv
#print axioms smooth
#print axioms compact
#print axioms gradient
#print axioms gradient_inside
#print axioms gradient_outside
#print axioms gradient_scaled
end WinterBump
end
end

/- Source file Formal/Lean/WinterLayer.lean -/
section

/-! The two-score layer in orthogonal coordinates.  The normal law
is Mathlib's standard real Gaussian, with an arbitrary offset c.
The transverse law can itself be any finite measure. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory Topology WinterWedge
namespace WinterLayer

def logistic (v : ℝ) : ℝ := Real.exp v / (1 + Real.exp v)^2
def cdf (v : ℝ) : ℝ := 1 - (1 + Real.exp v)⁻¹

theorem logistic_nonneg (v : ℝ) : 0 ≤ logistic v :=
  div_nonneg (Real.exp_pos _).le (sq_nonneg _)

theorem cdf_deriv (v : ℝ) : HasDerivAt cdf (logistic v) v := by
  have hp : 1 + Real.exp v ≠ 0 := by positivity
  unfold cdf
  simpa [logistic,Pi.inv_apply,neg_div] using
    ((((Real.hasDerivAt_exp v).const_add 1).inv hp).const_sub 1)

theorem logistic_cont : Continuous logistic := by
  exact Real.continuous_exp.div ((continuous_const.add Real.continuous_exp).pow 2)
    (fun x => by positivity)

theorem logistic_int : Integrable logistic := by
  refine integrable_of_intervalIntegral_norm_bounded 1
    (fun _ => logistic_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
    (tendsto_neg_atTop_atBot (G := ℝ)) tendsto_id ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, abs_of_nonneg (logistic_nonneg _)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => cdf_deriv x) (logistic_cont.intervalIntegrable _ _)]
  unfold cdf
  have hp : (1 + Real.exp (-x))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_right (Real.exp_pos _).le)
  have hn : 0 ≤ (1 + Real.exp (id x))⁻¹ := by positivity
  linarith

theorem logistic_mass : ∫ v, logistic v = 1 := by
  have bot : Tendsto cdf atBot (𝓝 0) := by
    unfold cdf
    simpa using
      (((Real.tendsto_exp_atBot.const_add 1).inv₀ (by simp)).const_sub 1)
  have top : Tendsto cdf atTop (𝓝 1) := by
    have hu : Tendsto (fun v => 1 + Real.exp v) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_left zero_le_one) Real.tendsto_exp_atTop
    unfold cdf
    simpa [Function.comp_def] using (tendsto_inv_atTop_zero.comp hu).const_sub 1
  simpa using integral_of_hasDerivAt_of_tendsto cdf_deriv logistic_int bot top

abbrev φ := gaussianPDFReal 0 1

theorem φcont : Continuous φ := by
  unfold φ gaussianPDFReal
  fun_prop

theorem scale (r l c : ℝ) (hr : 0 < r) (hl : 0 < l) (f : ℝ → ℝ) :
    r * (∫ t, f t ∂gaussianReal 0 1) =
      (∫ v, φ (c + (r*l)⁻¹ * v) * f (c + (r*l)⁻¹ * v)) / l := by
  have hs := Measure.integral_comp_mul_left (fun t => φ (c+t) * f (c+t)) ((r*l)⁻¹)
  have h := integral_add_left_eq_self (μ := volume) (fun t => φ t * f t) c
  simp only [inv_inv, abs_of_pos (mul_pos hr hl), smul_eq_mul] at hs
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, hs, h]
  simp only [smul_eq_mul,φ]
  field_simp
#print axioms logistic_mass
#print axioms scale

variable {V Y : Type} [MeasurableSpace Y] (L : Law V Y)

/-- After subtracting score j, score i is l*(t-c). Competitor k
has score L.a k y + L.b k y * (t-c). -/
def pair (l c : ℝ) (n : ℕ) (y : Y) (t : ℝ) :=
  Real.exp (rate n*l*(t-c)) /
    (1+Real.exp (rate n*l*(t-c)) +
      ∑ k ∈ L.K, Real.exp (rate n*(L.a k y + L.b k y * (t-c))))^2

def tilt (l v : ℝ) : Law V Y :=
  {L with b := fun k y => L.b k y * v / l - Real.log (1 + Real.exp v)}

def shift (l c : ℝ) (n : ℕ) (v : ℝ) : ℝ := c + (rate n*l)⁻¹*v

def attenuation (l : ℝ) (n : ℕ) (y : Y) (v : ℝ) : ℝ :=
  ((1+(tilt L l v).rest n y)⁻¹)^2

theorem hrate (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem split {l : ℝ} (hl : 0 < l) (c : ℝ) (n : ℕ) (y : Y) (v : ℝ) :
    pair L l c n y (shift l c n v) = attenuation L l n y v * logistic v := by
  have hr := hrate n
  have hu : 0 < 1 + Real.exp v := by positivity
  have t : rate n*l*(shift l c n v-c) = v := by
    unfold shift
    field_simp
    ring
  have s : (∑ k ∈ L.K, Real.exp (rate n*(L.a k y + L.b k y * (shift l c n v-c)))) =
      (1+Real.exp v)*(tilt L l v).rest n y := by
    rw [Law.rest, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change _ = (1 + Real.exp v) * (Real.exp (L.a k y * rate n) *
      Real.exp (L.b k y * v / l - Real.log (1 + Real.exp v)))
    have eq : rate n*(L.a k y + L.b k y * (shift l c n v-c)) =
        L.a k y * rate n + L.b k y * v/l := by unfold shift; field_simp; ring
    rw [eq,Real.exp_add,Real.exp_sub,Real.exp_log hu]
    field_simp
  rw [pair,t,s,← mul_one_add,attenuation,logistic]
  rw [mul_pow,div_mul_eq_div_div,inv_pow]
  ring

theorem attenuation_bound (l : ℝ) (n : ℕ) (y : Y) (v : ℝ) :
    ‖attenuation L l n y v‖ ≤ 1 := by
  have hp := (tilt L l v).rest_nonneg n y
  have hs := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (a := 1) hp)
  have hn : 0 ≤ (1+(tilt L l v).rest n y)⁻¹ := by positivity
  rw [attenuation,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith


theorem attenuation_limit (l : ℝ) :
    ∀ᵐ y ∂L.μ, ∀ v, Tendsto (fun n => attenuation L l n y v) atTop (𝓝 (L.win y)) := by
  filter_upwards [L.dichotomy] with y hy v
  rcases hy with ⟨h,hw⟩ | ⟨h,hw⟩
  · have hc := (((tilt L l v).rest_small y h).const_add (1:ℝ)).inv₀ (by simp)
    simpa [attenuation,hw] using hc.pow 2
  · have hc := tendsto_inv_atTop_zero.comp ((tilt L l v).denom_large y h)
    simpa [attenuation,hw,Function.comp_def] using hc.pow 2

def layer (l c : ℝ) (f : Y → ℝ → ℝ) (n : ℕ) (z : Y × ℝ) : ℝ :=
  (φ (shift l c n z.2) * f z.1 (shift l c n z.2) *
    attenuation L l n z.1 z.2) * logistic z.2

theorem layer_bound (l c : ℝ) (f : Y → ℝ → ℝ) {H : Y → ℝ}
    (dom : ∀ᵐ y ∂L.μ, ∀ t, ‖φ t * f y t‖ ≤ H y) (n : ℕ) :
    ∀ᵐ z ∂L.μ.prod (volume : Measure ℝ), ‖layer L l c f n z‖ ≤ H z.1 * logistic z.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae dom] with z hz
  rw [layer,norm_mul,norm_mul,Real.norm_eq_abs (logistic _),
    abs_of_nonneg (logistic_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (logistic_nonneg _)
  exact (mul_le_of_le_one_right (norm_nonneg _) (attenuation_bound L l n z.1 z.2)).trans (hz _)

theorem layer_limit {l : ℝ} (hl : 0 < l) (c : ℝ) (f : Y → ℝ → ℝ)
    (cont : ∀ᵐ y ∂L.μ, ContinuousAt (f y) c)
    {H : Y → ℝ} (iH : Integrable H L.μ)
    (dom : ∀ᵐ y ∂L.μ, ∀ t, ‖φ t * f y t‖ ≤ H y)
    (meas : ∀ n, AEStronglyMeasurable (layer L l c f n) (L.μ.prod volume)) :
    Tendsto (fun n => ∫ z, layer L l c f n z ∂L.μ.prod volume) atTop
      (𝓝 (∫ y, φ c * f y c * L.win y ∂L.μ)) := by
  let _ : IsFiniteMeasure L.μ := L.finite
  have idn := integral_prod_mul (μ := L.μ) (ν := volume)
    (fun y => φ c * f y c * L.win y) logistic
  rw [logistic_mass,mul_one] at idn
  rw [← idn]
  refine tendsto_integral_of_dominated_convergence _
    meas (iH.mul_prod logistic_int) (layer_bound L l c f dom) ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae cont,
    Measure.quasiMeasurePreserving_fst.ae (attenuation_limit L l)] with z hz hw
  have hs : Tendsto (fun n => shift l c n z.2) atTop (𝓝 c) := by
    have hu := tendsto_inv_atTop_zero.comp (rate_top.atTop_mul_const hl)
    simpa [shift,Function.comp_def] using (hu.mul_const z.2).const_add c
  exact (((φcont.continuousAt.tendsto.comp hs).mul (hz.tendsto.comp hs)).mul
    (hw z.2)).mul_const (logistic z.2)

theorem concentration {l : ℝ} (hl : 0 < l) (c : ℝ) (f : Y → ℝ → ℝ)
    (cont : ∀ᵐ y ∂L.μ, ContinuousAt (f y) c)
    {H : Y → ℝ} (iH : Integrable H L.μ)
    (dom : ∀ᵐ y ∂L.μ, ∀ t, ‖φ t * f y t‖ ≤ H y)
    (meas : ∀ n, AEStronglyMeasurable (layer L l c f n) (L.μ.prod volume)) :
    Tendsto (fun n => rate n * ∫ y, ∫ t, f y t * pair L l c n y t
        ∂gaussianReal 0 1 ∂L.μ) atTop
      (𝓝 ((∫ y, φ c * f y c * L.win y ∂L.μ) / l)) := by
  let _ : IsFiniteMeasure L.μ := L.finite
  refine ((layer_limit L hl c f cont iH dom meas).div_const l).congr'
    (Eventually.of_forall fun n => ?_)
  have hint := (iH.mul_prod logistic_int).mono' (meas n) (layer_bound L l c f dom n)
  dsimp only
  rw [integral_prod _ hint,← integral_div,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [scale (rate n) l c (hrate n) hl (fun t => f y t * pair L l c n y t)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  change layer L l c f n (y,v) = φ (shift l c n v) *
    (f y (shift l c n v) * pair L l c n y (shift l c n v))
  rw [split L hl]
  simp only [layer,mul_assoc]
#print axioms split
#print axioms layer_limit
#print axioms concentration


theorem measurable_layer (l c : ℝ) (f : Y → ℝ → ℝ)
    (ma : ∀ k, Measurable (L.a k)) (mb : ∀ k, Measurable (L.b k))
    (mf : Measurable (Function.uncurry f)) (n : ℕ) :
    AEStronglyMeasurable (layer L l c f n) (L.μ.prod volume) := by
  have hs : Measurable (fun z : Y × ℝ => shift l c n z.2) := by
    unfold shift
    fun_prop
  have he : Measurable (fun z : Y × ℝ => f z.1 (shift l c n z.2)) :=
    mf.comp (measurable_fst.prodMk hs)
  have ht : Measurable (fun z : Y × ℝ => attenuation L l n z.1 z.2) := by
    simp only [attenuation,Law.rest,tilt]
    fun_prop
  exact ((((φcont.measurable.comp hs).mul he).mul ht).mul
    (logistic_cont.measurable.comp measurable_snd)).aestronglyMeasurable
#print axioms measurable_layer
end WinterLayer
end
end

/- Source file Formal/Lean/WinterFluxLimit.lean -/
section

/-! Passing a regularised minimum to the interface.  The edge correction
is uniform in the chosen minimisers.  There is no boundedness hypothesis
on them, no spectral gap and no connectedness hypothesis on the graph. -/
noncomputable section
open Filter Topology
namespace WinterFluxLimit

def cost (m b q t : ℝ) : ℝ := q + 2 * b * t + m * t^2

theorem complete {m : ℝ} (hm : 0 < m) (b q t a : ℝ) :
    q - (b - a)^2 / m + 2 * a * t ≤ cost m b q t := by
  unfold cost
  field_simp
  nlinarith [sq_nonneg (m*t+b-a)]

/-- A lower support with the *limiting* slope, uniformly in t.
Inactive edges have zero limiting moments and nonnegative cost. -/
theorem edge {m b q : ℕ → ℝ} {M B Q : ℝ}
    (hm : Tendsto m atTop (𝓝 M)) (hb : Tendsto b atTop (𝓝 B))
    (hq : Tendsto q atTop (𝓝 Q)) (act : 0 < M ∨ (B = 0 ∧ Q = 0))
    (nn : ∀ n t, 0 ≤ cost (m n) (b n) (q n) t) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 Q) ∧
      ∀ᶠ n in atTop, ∀ t, r n + 2 * B * t ≤ cost (m n) (b n) (q n) t := by
  rcases act with ha | ⟨hb0,hq0⟩
  · refine ⟨fun n => q n - (b n - B)^2 / m n, ?_, ?_⟩
    · simpa using hq.sub (((hb.sub_const B).pow 2).div hm ha.ne')
    · filter_upwards [hm.eventually (lt_mem_nhds ha)] with n hn
      exact fun t => complete hn _ _ _ _
  · subst B
    subst Q
    exact ⟨fun _ => 0, tendsto_const_nhds, Eventually.of_forall
      fun n t => by simpa using nn n t⟩

variable {E C : Type} [Fintype E]

/-- The centred jump inequality follows from ordinary moment convergence
and *any* choices of regularised constants attaining the upper bound.
The regularised upper bound may include a vanishing error. -/
theorem pass (d : C → E → ℝ) {m b q : E → ℕ → ℝ} {M B Q : E → ℝ}
    (hm : ∀ e, Tendsto (m e) atTop (𝓝 (M e)))
    (hb : ∀ e, Tendsto (b e) atTop (𝓝 (B e)))
    (hq : ∀ e, Tendsto (q e) atTop (𝓝 (Q e)))
    (act : ∀ e, 0 < M e ∨ (B e = 0 ∧ Q e = 0))
    (nn : ∀ e n t, 0 ≤ cost (m e n) (b e n) (q e n) t)
    (center : ∀ c, ∑ e, B e * d c e = 0)
    {g : ℕ → ℝ} {G : ℝ} (hg : Tendsto g atTop (𝓝 G))
    (h : ∀ n, ∃ c, ∑ e, cost (m e n) (b e n) (q e n) (d c e) ≤ g n) :
    ∑ e, Q e ≤ G := by
  choose r hr ht using fun e => edge (hm e) (hb e) (hq e) (act e) (nn e)
  refine le_of_tendsto_of_tendsto
    (tendsto_finsetSum Finset.univ (fun e _ => hr e)) hg ?_
  filter_upwards [eventually_all.mpr ht] with n hn
  obtain ⟨c,hc⟩ := h n
  have he := Finset.sum_le_sum (s := Finset.univ) (fun e _ => hn e (d c e))
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, center c,
    mul_zero, add_zero] at he
  exact he.trans hc
#print axioms complete
#print axioms edge
#print axioms pass
end WinterFluxLimit
end
end

/- Source file Formal/Lean/WinterTangential.lean -/
section
/-!
Use a single operator on all test functions. For e = {i,j}, take
S e = s_i + s_j. At almost every point of the winning interface e,
this pair score strictly exceeds all other pair scores. The formula
below avoids differentiating any singular distance to a junction.
-/
open MeasureTheory Filter Topology WinterWedge Real
noncomputable section
namespace WinterTangential
variable {E X : Type} [Fintype E] [DecidableEq E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
variable (S : E → X → ℝ) (P : E → X → X)

def wins (e : E) (x : X) := ∀ j, j ≠ e → S j x < S e x

def cut (m : ℕ) (e : E) (x : X) : ℝ :=
  ∏ j ∈ Finset.univ.erase e, smoothTransition (rate m * (S e x - S j x))

def extend (m : ℕ) (h : X → ℝ) (x : X) : ℝ :=
  h x + ∑ j, cut S m j x * (h (P j x) - h x)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem cut_range (m : ℕ) (e : E) (x : X) :
    0 ≤ cut S m e x ∧ cut S m e x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => smoothTransition.nonneg _),
   Finset.prod_le_one₀ (fun _ _ => smoothTransition.nonneg _)
      (fun _ _ => smoothTransition.le_one _)⟩

theorem cut_C1 (s : ∀ j, ContDiff ℝ 1 (S j)) (m : ℕ) (e : E) :
    ContDiff ℝ 1 (cut S m e) := by
  unfold cut
  apply contDiff_prod
  intro j _
  exact smoothTransition.contDiff.comp (contDiff_const.mul ((s e).sub (s j)))

theorem extend_C1 (s : ∀ j, ContDiff ℝ 1 (S j)) (p : ∀ j, ContDiff ℝ 1 (P j))
    (m : ℕ) {h : X → ℝ} (hh : ContDiff ℝ 1 h) :
    ContDiff ℝ 1 (extend S P m h) := by
  unfold extend
  exact hh.add (ContDiff.sum fun j _ =>
    (cut_C1 S s m j).mul ((hh.comp (p j)).sub hh))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem extend_sub (m : ℕ) (h g : X → ℝ) :
    extend S P m (h - g) = extend S P m h - extend S P m g := by
  ext x
  simp only [extend,Pi.sub_apply]
  rw [add_sub_add_comm,← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {S P} {e : E} {x : X}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem eventually_one (w : wins S e x) :
    ∀ᶠ m in atTop, cut S m e x = 1 := by
  have he : ∀ᶠ m in atTop, ∀ j ∈ Finset.univ.erase e,
      1 ≤ rate m * (S e x - S j x) := by
    refine (Finset.eventually_all _).mpr ?_
    intro j hj
    exact (rate_top.atTop_mul_const (sub_pos.mpr
      (w j (Finset.mem_erase.mp hj).1))).eventually (eventually_ge_atTop _)
  filter_upwards [he] with m hm
  exact Finset.prod_eq_one fun j hj => smoothTransition.one_of_one_le (hm j hj)

theorem local_formula (s : ∀ j, ContDiff ℝ 1 (S j)) (w : wins S e x)
    (P : E → X → X) (m : ℕ) (h : X → ℝ) :
    extend S P m h =ᶠ[𝓝 x] fun y => h y + cut S m e y * (h (P e y) - h y) := by
  have hu : ∀ᶠ y in 𝓝 x, wins S e y := by
    unfold wins
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = e
    · exact Eventually.of_forall fun _ h => False.elim (h hj)
    · filter_upwards [((s j).continuous.continuousAt.eventually_lt
        (s e).continuous.continuousAt (w j hj))] with y hy
      exact fun _ => hy
  filter_upwards [hu] with y hy
  unfold extend
  rw [Finset.sum_eq_single e]
  · intro j _ hj
    have hc : cut S m j y = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr
        ⟨Ne.symm hj, Finset.mem_univ _⟩) ?_
      apply smoothTransition.zero_of_nonpos
      exact mul_nonpos_of_nonneg_of_nonpos (by unfold rate; positivity)
        (sub_nonpos.mpr (hy j hj).le)
    rw [hc, zero_mul]
  · simp

theorem trace (s : ∀ j, ContDiff ℝ 1 (S j)) (w : wins S e x)
    (fix : P e x = x) (m : ℕ) (h : X → ℝ) :
    extend S P m h x = h x := by
  rw [(local_formula s w P m h).eq_of_nhds,fix]
  simp

theorem derivative (s : ∀ j, ContDiff ℝ 1 (S j)) (w : wins S e x)
    (fix : P e x = x) (m : ℕ) {h : X → ℝ} (hh : ContDiff ℝ 1 h)
    {T : X →L[ℝ] X} (hp : HasFDerivAt (P e) T x) :
    fderiv ℝ (extend S P m h) x = (1 - cut S m e x) • fderiv ℝ h x +
      cut S m e x • (fderiv ℝ h x).comp T := by
  have dh := (hh.differentiable one_ne_zero x).hasFDerivAt
  have dg := (hh.differentiable one_ne_zero (P e x)).hasFDerivAt.comp x hp
  have dc := ((cut_C1 S s m e).differentiable one_ne_zero x).hasFDerivAt
  have D := dh.fun_add (dc.fun_mul (dg.fun_sub dh))
  simp only [Function.comp_apply] at D
  rw [(local_formula s w P m h).fderiv_eq,D.fderiv]
  simp only [fix,sub_self,zero_smul,add_zero,sub_smul,one_smul,smul_sub]
  abel
#print axioms derivative

theorem contract (s : ∀ j, ContDiff ℝ 1 (S j)) (w : wins S e x)
    (fix : P e x = x) (m : ℕ) {h : X → ℝ} (hh : ContDiff ℝ 1 h)
    {T : X →L[ℝ] X} (hp : HasFDerivAt (P e) T x) (ht : ‖T‖ ≤ 1) :
    ‖fderiv ℝ (extend S P m h) x‖ ≤ ‖fderiv ℝ h x‖ := by
  rw [derivative s w fix m hh hp]
  apply (norm_add_le _ _).trans
  obtain ⟨hl,hu⟩ := cut_range S m e x
  rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu),
    Real.norm_eq_abs,abs_of_nonneg hl]
  have hc := ((fderiv ℝ h x).opNorm_comp_le T).trans
    (mul_le_of_le_one_right (norm_nonneg _) ht)
  nlinarith [mul_le_mul_of_nonneg_left hc hl]

variable [MeasurableSpace X] [BorelSpace X]
theorem energy_limit (s : ∀ j, ContDiff ℝ 1 (S j)) (p : ∀ j, ContDiff ℝ 1 (P j))
    {h : X → ℝ} (hh : ContDiff ℝ 1 h) {μ : Measure X}
    (hi : Integrable (fun x => ‖fderiv ℝ h x‖^2) μ)
    {T : X →L[ℝ] X} (ht : ‖T‖ ≤ 1)
    (good : ∀ᵐ x ∂μ, wins S e x ∧ P e x = x ∧ HasFDerivAt (P e) T x) :
    Tendsto (fun m => ∫ x, ‖fderiv ℝ (extend S P m h) x‖^2 ∂μ) atTop
      (𝓝 (∫ x, ‖(fderiv ℝ h x).comp T‖^2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun m => ?_) hi
    (fun m => ?_) ?_
  · exact ((((extend_C1 S P s p m hh).continuous_fderiv one_ne_zero).norm).pow 2).aestronglyMeasurable
  · filter_upwards [good] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (contract s hx.1 hx.2.1 m hh hx.2.2 ht) _
  · filter_upwards [good] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_one hx.1] with m hm
    simp [derivative s hx.1 hx.2.1 m hh hx.2.2,hm]

#print axioms cut_C1
#print axioms extend_C1
#print axioms extend_sub
#print axioms trace
#print axioms contract
#print axioms energy_limit
end WinterTangential
end
end

/- Source file Formal/Lean/WinterInterface.lean -/
section

/-! Gluing in a real Hilbert space. The regularised inequality and
the geometric chart data are inputs. Neither the inequality on the
interfaces nor convergence of any moment is an input. -/
noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory WinterWedge WinterLayer
  WinterFluxLimit WinterTangential
open scoped RealInnerProductSpace
namespace WinterInterface
variable {E X C V Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def tang (r : X) : X →L[ℝ] X :=
  ContinuousLinearMap.id ℝ X - (‖r‖^2)⁻¹ • (innerSL ℝ r).smulRight r

theorem tang_apply (r v : X) : tang r v = v - (⟪r,v⟫ / ‖r‖^2) • r := by
  simp [tang,smul_smul,div_eq_mul_inv,mul_comm]

theorem tang_norm (r v : X) : ‖tang r v‖^2 = ‖v‖^2 - ⟪r,v⟫^2 / ‖r‖^2 := by
  rw [tang_apply,norm_sub_sq_real,real_inner_smul_right,real_inner_comm r v,
    norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  by_cases hr : r = 0
  · simp [hr]
  have hn := norm_ne_zero_iff.mpr hr
  field_simp
  ring

theorem tang_contract (r : X) : ‖tang r‖ ≤ 1 := by
  refine (tang r).opNorm_le_bound zero_le_one fun x => ?_
  rw [one_mul,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),tang_norm]
  exact sub_le_self _ (by positivity)

theorem tang_dual (r v : X) : (innerSL ℝ v).comp (tang r) = innerSL ℝ (tang r v) := by
  ext x
  simp only [ContinuousLinearMap.comp_apply,innerSL_apply_apply,tang_apply,inner_sub_left,
    inner_sub_right,real_inner_smul_right,real_inner_smul_left,real_inner_comm r v]
  ring

variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y]
omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [BorelSpace X] in
theorem expand_cost (ν : Measure X) [IsFiniteMeasure ν] {g : X → ℝ}
    (i : Integrable g ν) (j : Integrable (fun x => g x ^ 2) ν) (t : ℝ) :
    cost (∫ _ : X, (1:ℝ) ∂ν) (∫ x, g x ∂ν) (∫ x, g x^2 ∂ν) t =
      ∫ x, (g x+t)^2 ∂ν := by
  have eq : (fun x => (g x+t)^2) =
      fun x => (g x^2 + (2*t) * g x) + t^2 := by funext x; ring
  have hsum : Integrable (fun x => g x^2 + (2*t) * g x) ν := j.add (i.const_mul _)
  rw [eq,integral_add hsum (integrable_const _),
    integral_add j (i.const_mul _),integral_const_mul,integral_const,integral_const]
  simp only [cost,smul_eq_mul]
  ring

/-- An orthogonal chart. μ is the surface measure including Gaussian density
and reciprocal slope. ν is the regularised volume measure including rate. -/
structure Chart (V Y : Type) [MeasurableSpace Y] (μ : Measure X) where
  ν : ℕ → Measure X
  fin : IsFiniteMeasure μ
  finite : ∀ n, IsFiniteMeasure (ν n)
  L : Law V Y
  ma : ∀ k, Measurable (L.a k)
  mb : ∀ k, Measurable (L.b k)
  l : ℝ
  c : ℝ
  pos : 0 < l
  chart : Y → ℝ → X
  measurable : Measurable (Function.uncurry chart)
  cont : ∀ y, ContinuousAt (chart y) c
  volume_eq : ∀ n f, Continuous f → Integrable f (ν n) →
    (∫ x, f x ∂ν n) = rate n * ∫ y, ∫ t, f (chart y t) * pair L l c n y t
      ∂gaussianReal 0 1 ∂L.μ
  surface_eq : ∀ f : X → ℝ, Continuous f →
    (∫ x, f x ∂μ) = (∫ y, φ c * f (chart y c) * L.win y ∂L.μ) / l

variable {μ₀ : Measure X}

def Admissible (A : Chart V Y μ₀) (f : X → ℝ) :=
  (∀ n, Integrable f (A.ν n)) ∧ ∃ H, Integrable H A.L.μ ∧
    ∀ᵐ y ∂A.L.μ, ∀ t, ‖φ t * f (A.chart y t)‖ ≤ H y

omit [InnerProductSpace ℝ X] in
theorem moment (A : Chart V Y μ₀) {f : X → ℝ} (hf : Continuous f)
    (a : Admissible A f) :
    Tendsto (fun n => ∫ x, f x ∂A.ν n) atTop (𝓝 (∫ x, f x ∂μ₀)) := by
  obtain ⟨i,H,hH,dom⟩ := a
  rw [A.surface_eq f hf]
  simp_rw [fun n => A.volume_eq n f hf (i n)]
  let F := fun y t => f (A.chart y t)
  exact concentration A.L A.pos A.c F (Eventually.of_forall fun y =>
    hf.continuousAt.comp (A.cont y)) hH dom
    (measurable_layer A.L A.l A.c F A.ma A.mb (hf.measurable.comp A.measurable))
#print axioms moment
#print axioms tang_norm
#print axioms expand_cost

variable [Fintype E] [DecidableEq E]

def project (r z : E → X) (a : E) (x : X) := tang (r a) x + z a

def test (S : E → X → ℝ) (r z : E → X) (h : E → X → ℝ)
    (m : ℕ) (a : E) := extend S (project r z) m (h a)

def energy (f : X → ℝ) (x : X) := ‖fderiv ℝ f x‖^2

/-- S is a family of pair scores and z gives the normal offsets.
The last field is the regularised full-gradient estimate, before passage
to the hypersurfaces. The constants need not converge. -/
structure Input (V Y : Type) [MeasurableSpace Y] (d : C → E → ℝ)
    (μ : E → Measure X) (r : E → X) (h : E → X → ℝ) where
  A : ∀ a, Chart V Y (μ a)
  S : E → X → ℝ
  z : E → X
  smooth : ∀ a, ContDiff ℝ 1 (S a)
  good : ∀ a, ∀ᵐ x ∂μ a, wins S a x ∧ project r z a x = x
  mass : ∀ a, Admissible (A a) (fun _ => 1)
  linear : ∀ m a, Admissible (A a) (test S r z h m a)
  square : ∀ m a, Admissible (A a) (fun x => test S r z h m a x ^ 2)
  grad : ∀ m a, Admissible (A a) (energy (test S r z h m a))
  volume : ∀ m n, ∃ c, (∑ a, ∫ x, (test S r z h m a x + d c a)^2 ∂(A a).ν n) ≤
    ∑ a, ∫ x, energy (test S r z h m a) x ∂(A a).ν n

variable {d : C → E → ℝ} {μ : E → Measure X} {r : E → X} {h : E → X → ℝ}

omit [MeasurableSpace X] [BorelSpace X] [Fintype E] [DecidableEq E] in
theorem proj_smooth (r z : E → X) (a : E) : ContDiff ℝ 1 (project r z a) :=
  (tang (r a)).contDiff.add contDiff_const

omit [BorelSpace X] in
theorem on_trace (I : Input V Y d μ r h) (m : ℕ) (a : E) :
    test I.S r I.z h m a =ᵐ[μ a] h a := by
  filter_upwards [I.good a] with x hx
  exact trace I.smooth hx.1 hx.2 m (h a)

theorem jump (I : Input V Y d μ r h)
    (hh : ∀ a, ContDiff ℝ 1 (h a))
    (center : ∀ c, ∑ a, (∫ x, h a x ∂μ a) * d c a = 0) (m : ℕ) :
    (∑ a, ∫ x, h a x ^ 2 ∂μ a) ≤
      ∑ a, ∫ x, energy (test I.S r I.z h m a) x ∂μ a := by
  let g := test I.S r I.z h m
  have hg (a : E) : ContDiff ℝ 1 (g a) :=
    extend_C1 I.S _ I.smooth (proj_smooth r I.z) m (hh a)
  have hb (a : E) : Tendsto (fun n => ∫ x, g a x ∂(I.A a).ν n)
      atTop (𝓝 (∫ x, h a x ∂μ a)) := by
    rw [← integral_congr_ae (on_trace I m a)]
    exact moment _ (hg a).continuous (I.linear m a)
  have hq (a : E) : Tendsto (fun n => ∫ x, g a x^2 ∂(I.A a).ν n)
      atTop (𝓝 (∫ x, h a x^2 ∂μ a)) := by
    have eq : (fun x => g a x^2) =ᵐ[μ a] (fun x => h a x^2) := by
      filter_upwards [on_trace I m a] with x hx
      exact congrArg (fun t : ℝ => t^2) hx
    rw [← integral_congr_ae eq]
    exact moment _ ((hg a).continuous.pow 2) (I.square m a)
  have he (a : E) : Continuous (energy (g a)) :=
    ((hg a).continuous_fderiv one_ne_zero).norm.pow _
  have hx (a : E) (n : ℕ) (t : ℝ) :=
    let _ := (I.A a).finite n
    expand_cost ((I.A a).ν n) ((I.linear m a).1 n) ((I.square m a).1 n) t
  refine pass d (fun a => moment (I.A a) continuous_const (I.mass a)) hb hq ?_ ?_ center
    (tendsto_finsetSum Finset.univ fun a _ => moment (I.A a) (he a) (I.grad m a)) ?_
  · intro a
    by_cases hz : μ a = 0
    · right
      simp [hz]
    · let _ := (I.A a).fin
      let _ : NeZero (μ a) := ⟨hz⟩
      left
      simp [integral_const]
  · intro a n t
    rw [hx a n t]
    exact integral_nonneg (fun _ => sq_nonneg _)
  · intro n
    obtain ⟨c,hc⟩ := I.volume m n
    refine ⟨c, le_trans (le_of_eq ?_) hc⟩
    exact Finset.sum_congr rfl fun a _ => hx a n (d c a)
#print axioms jump

/-- Tangential jump bound, for any centred C¹ tests with the chart and
regularisation data above. No genericity of the meeting angles is used. -/
theorem tangential (I : Input V Y d μ r h)
    (hh : ∀ a, ContDiff ℝ 1 (h a))
    (hi : ∀ a, Integrable (energy (h a)) (μ a))
    (center : ∀ c, ∑ a, (∫ x, h a x ∂μ a) * d c a = 0) :
    (∑ a, ∫ x, h a x ^ 2 ∂μ a) ≤
      ∑ a, ∫ x, ‖(fderiv ℝ (h a) x).comp (tang (r a))‖^2 ∂μ a := by
  have good (a : E) : ∀ᵐ x ∂μ a, wins I.S a x ∧ project r I.z a x = x ∧
      HasFDerivAt (project r I.z a) (tang (r a)) x := by
    filter_upwards [I.good a] with x hx
    exact ⟨hx.1,hx.2,(tang (r a)).hasFDerivAt.add_const (I.z a)⟩
  refine ge_of_tendsto (tendsto_finsetSum Finset.univ fun a _ =>
    energy_limit I.smooth (proj_smooth r I.z) (hh a) (hi a)
      (tang_contract (r a)) (good a)) ?_
  exact Eventually.of_forall (jump I hh center)

theorem affine (d : C → E → ℝ) (μ : E → Measure X) (r v : E → X)
    (h : E → X → ℝ) (b : E → ℝ) (ha : ∀ a x, h a x = ⟪v a,x⟫ + b a)
    (center : ∀ c, ∑ a, (∫ x, h a x ∂μ a) * d c a = 0)
    (data : Input V Y d μ r h) :
    (∑ a, ∫ x, h a x ^ 2 ∂μ a) ≤
      ∑ a, (μ a).real Set.univ * (‖v a‖^2 - ⟪r a,v a⟫^2 / ‖r a‖^2) := by
  have eq (a : E) : h a = fun x => innerSL ℝ (v a) x + b a := funext (ha a)
  have hh (a : E) : ContDiff ℝ 1 (h a) := by
    rw [eq]
    exact (innerSL ℝ (v a)).contDiff.add contDiff_const
  have der (a : E) (x : X) : fderiv ℝ (h a) x = innerSL ℝ (v a) := by
    rw [eq]
    exact ((innerSL ℝ (v a)).hasFDerivAt.add_const (b a)).fderiv
  have hi (a : E) : Integrable (energy (h a)) (μ a) := by
    let _ := (data.A a).fin
    unfold energy
    simp_rw [der]
    exact integrable_const _
  refine (tangential data hh hi center).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [der,tang_dual,innerSL_apply_norm,tang_norm,integral_const,smul_eq_mul]

#print axioms tangential
#print axioms affine
end WinterInterface
end
end

/- Source file Formal/Lean/WinterPatchIntegral.lean -/
section
open Set MeasureTheory Filter Topology WinterCells WinterBump WinterInterface
open scoped RealInnerProductSpace Pointwise
noncomputable section
namespace WinterRadial
set_option maxHeartbeats 850000
variable {H W V : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W]

def term (φ h : W → ℝ) (u v x : W) :=
   fderiv ℝ φ x (tang u v) - h x * φ x

omit [MeasurableSpace W] [BorelSpace W] in
theorem outside (h : W → ℝ) (u v c x : W) {ε : ℝ} (he : 0 < ε) (hx : ε ≤ ‖x-c‖) :
    term (bump c ε) h u v x = 0 := by
  rw [term,gradient_outside c x _ he hx,bump_outside c x he hx,mul_zero,sub_zero]

omit [MeasurableSpace W] [BorelSpace W] in
theorem inside (h ρ : W → ℝ) (u v c x : W) {ε : ℝ} (he : 0 < ε) (hx : ‖x‖ ≤ ε)
    (or : ⟪u,x⟫ = 0) :
    term (bump c ε) h u v (c+x) * ρ (c+x) = residual ρ h v c (c+x) ε := by
  rcases hx.eq_or_lt with q|q
  · have a : ‖c+x-c‖ = ε := by rwa [add_sub_cancel_left]
    rw [outside h u v c _ he a.ge,residual,a,div_self he.ne']
    ring
  have a : ‖c+x-c‖ < ε := by rwa [add_sub_cancel_left]
  rw [term,gradient_inside _ _ _ he a,bump_inside c _ he a,residual,
     add_sub_cancel_left,tang_apply,inner_sub_left,real_inner_smul_left,or,mul_zero,sub_zero]

variable {r : V → W} {b : V → ℝ} {i j : V} {c N : W} {δ : ℝ}

omit [MeasurableSpace W] [BorelSpace W] in
theorem integral_zoom [Fintype V] (A : H →ₗᵢ[ℝ] W) {n : H} (hn : ‖n‖ = 1) (an : A n = -N)
    (orth : ∀ u, ⟪r j - r i,A u⟫ = 0)
    (loc : ∀ z : W, ‖z‖ < δ → (strictPair r b i j (c+z) ↔
      ⟪r j-r i,z⟫ = 0 ∧ ⟪N,z⟫ < 0))
    {ε : ℝ} (he : 0 < ε) (le : ε < δ) (ρ h : W → ℝ) (v : W) :
    (∫ u in {u | strictPair r b i j (c + A u)},
      term (bump c ε) h (r j-r i) v (c+A u) * ρ (c+A u)) =
      onSheet A n ρ h v c ε := by
  let S := {u | strictPair r b i j (c + A u)}
  let B := {u : H | ‖u‖ ≤ ε}
  have mb : MeasurableSet B := measurableSet_le continuous_norm.measurable measurable_const
  let g (u : H) := term (bump c ε) h (r j-r i) v (c+A u) * ρ (c+A u)
  have cut : B.indicator g = g := by
    funext u
    by_cases m : u ∈ B
    · exact indicator_of_mem m _
    · have hε : ε ≤ ‖c + A u - c‖ := by
        rw [add_sub_cancel_left,A.norm_map];exact (lt_of_not_ge m).le
      rw [indicator_of_notMem m]
      simp only [g,outside h _ v c _ he hε,zero_mul]
  change (∫ u in S, g u) = _
  rw [←cut,setIntegral_indicator mb]
  have dom : S ∩ B =ᵐ[volume] (ε • D n : Set H) := domain_zoom A hn an orth loc he le
  unfold onSheet
  rw [←setIntegral_congr_set dom]
  have ms : MeasurableSet S := by
    have sa (l : V) : Continuous (fun u : H => ⟪r l,c+A u⟫+b l) :=
      (continuous_const.inner (continuous_const.add A.continuous)).add continuous_const
    unfold S strictPair
    simp only [ofPred_and, ofPred_forall]
    exact (isClosed_eq (sa i) (sa j)).measurableSet.inter
      (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
        MeasurableSet.iInter fun _ => measurableSet_lt (sa l).measurable (sa i).measurable)
  apply setIntegral_congr_fun (ms.inter mb)
  intro u hu
  exact inside h ρ _ v c (A u) he (by rw [A.norm_map];exact hu.2) (orth u)

#print axioms outside
#print axioms inside
#print axioms integral_zoom
end WinterRadial
end
end
