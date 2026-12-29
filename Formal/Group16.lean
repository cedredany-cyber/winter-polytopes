module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group15
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/- Source file Formal/Lean/WinterMoment.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : ℝ → V → W} {b : ℝ → V → ℝ} {w : V → W} {d : V → ℝ} {a : W} {s : ℝ}

theorem moment_differentiable (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,r s i⟫))
    (hp : ∀ i, WinterWinner.mass (r s) (b s) i ≠ 0)
    (dr : ∀ i, HasDerivAt (fun t => r t i) (w i) s)
    (db : ∀ i, HasDerivAt (fun t => b t i) (d i) s) (i : V) :
    DifferentiableAt ℝ (fun t => moment (r t) (b t) i) s := by
  let e := stdOrthonormalBasis ℝ W
  have D (v : W) : DifferentiableAt ℝ (fun t => ⟪v,moment (r t) (b t) i⟫) s := by
    have d₁ := slice_derivative ha h hp dr db
      (frame a (fun _ => v) (fun _ => 0)) i
    simp only [frame_integral ha,mul_zero,add_zero] at d₁
    exact d₁.differentiableAt
  have f : (fun t => moment (r t) (b t) i) =
      fun t => ∑ j, ⟪e j,moment (r t) (b t) i⟫ • e j :=
    funext fun _ => (e.sum_repr' _).symm
  rw [f]
  exact DifferentiableAt.fun_sum fun j _ => (D (e j)).smul_const (e j)

theorem mass_response (ha : ‖a‖ = 1) (h : Function.Injective (fun i => ⟪a,r s i⟫))
    (hp : ∀ i, WinterWinner.mass (r s) (b s) i ≠ 0)
    (dr : ∀ i, HasDerivAt (fun t => r t i) (w i) s)
    (db : ∀ i, HasDerivAt (fun t => b t i) (d i) s) {α : V → ℝ}
    (m : ∀ᶠ t in 𝓝 s, mass (r t) (b t) = α) (z : V → W) (c : V → ℝ) :
    (∑ i, ⟪z i,deriv (fun t => M r b t i) s⟫) =
      (1/2:ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ y,
        (frame a (r s) (b s)).crossing (frame a z c) (frame a w d) i j y ∂stdGaussian W := by
  have D (i : V) : HasDerivAt (fun t => ⟪z i,M r b t i⟫ + mass (r t) (b t) i * c i)
      ⟪z i,deriv (fun t => M r b t i) s⟫ s := by
    have H : HasDerivAt (fun t => M r b t i) (deriv (fun t => M r b t i) s) s :=
      (moment_differentiable ha h hp dr db i).hasDerivAt
    apply HasDerivAt.congr_of_eventuallyEq (f:=fun t => ⟪z i,M r b t i⟫ + α i * c i)
    · simpa using ((hasDerivAt_const s (z i)).inner ℝ H).add_const (α i * c i)
    filter_upwards [m] with t ht
    rw [ht]
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => D i)).unique
    (affine_derivative ha h hp dr db z c)

#print axioms moment_differentiable
#print axioms mass_response
end WinterSlice
end
end

/- Source file Formal/Lean/WinterAtlas.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

variable {r : V → W} {b : V → ℝ} {a : W}

def Good (r : V → W) (a : W) := ‖a‖ = 1 ∧ Function.Injective (fun i => ⟪a,r i⟫)

omit [Nonempty V] [DecidableEq V] in
theorem generic_axis (hr : Function.Injective r) {v : W} (hv : v ≠ 0) :
    ∃ a, Good r a ∧ ⟪a,v⟫ ≠ 0 := by
  have E : ∀ᵐ x ∂stdGaussian W, ∀ i j, i ≠ j → ⟪r i - r j,x⟫ ≠ 0 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i = j
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    exact (hyperplane (sub_ne_zero.mpr (hr.ne h)) 0).mono fun _ e _ => e
  obtain ⟨x,hx,h⟩ := (E.and (hyperplane hv 0)).exists
  have nx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (by rintro rfl; simp at h)
  refine ⟨‖x‖⁻¹ • x, ⟨?_,?_⟩,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ nx]
  · intro i j e
    by_contra n
    apply hx i j n
    simp only [real_inner_smul_left] at e
    rw [inner_sub_left, real_inner_comm x (r i), real_inner_comm x (r j), sub_eq_zero]
    exact mul_left_cancel₀ (inv_ne_zero nx) e
  · rw [real_inner_smul_left, real_inner_comm]
    exact mul_ne_zero (inv_ne_zero nx) h

omit [Nonempty V] [DecidableEq V] in
theorem choose_axis [Nontrivial W] (hr : Function.Injective r) : ∃ a, Good r a := by
  obtain ⟨v,hv⟩ := exists_ne (0:W)
  obtain ⟨a,ha,_⟩ := generic_axis hr hv
  exact ⟨a,ha⟩

def atlas (hr : Function.Injective r) (ha : ‖a‖ = 1) (b : V → ℝ) :
    Gaps.Atlas {q // Good r q} (frame a r b) r (moment r b) where
  chart q := frame q.val r b
  axis q := q.val
  separates x y same := by
    by_contra n
    obtain ⟨v,hv,nv⟩ := generic_axis hr (sub_ne_zero.mpr n)
    exact nv ((inner_sub_right _ _ _).trans (sub_eq_zero.mpr (same ⟨v,hv⟩)))
  distinct q := q.property.2
  component _ _ := rfl
  measure q i j t := by
    let B := fun l => b l + t * Gaps.delta j l
    exact (frame_mass q.property.1 r B i).trans (frame_mass ha r B i).symm
  coordinate q i := by
    rw [← frame_axis q.property.1, frame_integral q.property.1]
    simp

theorem measure_flux (g : Good r a)
    (hp : ∀ i, WinterWinner.mass r b i ≠ 0) (z : V → W) :
    (∑ i, ⟪z i, moment r b i⟫) =
      (1/2:ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i,
        (frame a r b).weight i j * ⟪z i-z j, r i-r j⟫ := by
  have hr : Function.Injective r := fun _ _ e => g.2 (by dsimp only; rw [e])
  exact (frame a r b).sum_flux g.2 (fun i => by rw [frame_mass g.1];exact hp i)
    (atlas hr g.1 b) z

#print axioms generic_axis
#print axioms atlas
#print axioms measure_flux
end WinterSlice
end
end

/- Source file Formal/Lean/WinterAffineGauge.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

variable {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ}
  {a : W} {s : ℝ} {d : V → ℝ} (p : Path α r b)

omit [DecidableEq V] [FiniteDimensional ℝ W] [BorelSpace W] [MeasurableSpace W] in
theorem gauge_domain (r : V → W) (b : V → ℝ) (i : V) (z : ℝ) :
    domain r (fun j => b j + z) i = domain r b i := by
  ext x
  have E : top r (fun j => b j + z) x = top r b x + z := by
    obtain ⟨k,_,ek⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j => ⟪r j,x⟫ + b j)
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun j hj => by
        dsimp only
        rw [← add_assoc]
        exact add_le_add_left (Finset.le_sup' (fun l => ⟪r l,x⟫ + b l) hj) z)
    · unfold top
      rw [ek, add_assoc]
      exact Finset.le_sup' (fun l => ⟪r l,x⟫ + (b l+z)) (Finset.mem_univ _)
  change ⟪r i,x⟫+(b i+z) = top r (fun j => b j + z) x ↔ _
  rw [E,← add_assoc,add_left_inj]
  rfl

theorem gauge_differential (hs : s ∈ I) (g : Good (r s) a)
    (diff : ∀ i j, HasDerivAt (fun t => b t i-b t j) (d i-d j) s) :
    (∀ i, DifferentiableAt ℝ (fun t => M r b t i) s) ∧
    (∀ z c, (∑ i, ⟪z i,deriv (fun t => M r b t i) s⟫) =
      (1/2:ℝ) * ∑ i, ∑ j ∈ Finset.univ.erase i, ∫ y,
        (frame a (r s) (b s)).crossing (frame a z c) (frame a (p.vel s) d) i j y
        ∂stdGaussian W) := by
  let o := Classical.arbitrary V
  let l := fun t => -b t o + (b s o + (t-s)*d o)
  let B := fun t i => b t i + l t
  have e : B s = b s := by funext i; simp [B,l]
  have db (i : V) : HasDerivAt (fun t => B t i) (d i) s := by
    have H := (diff i o).fun_add ((((hasDerivAt_id' s).sub_const s).mul_const (d o)).const_add (b s o))
    simp only [one_mul,sub_add_cancel] at H
    simpa only [B,l,sub_eq_add_neg,add_assoc] using H
  have mm : M r B = M r b := by
    funext t i
    unfold M WinterWinner.moment B
    rw [gauge_domain]
  have m (t) (ht : t ∈ I) : mass (r t) (B t) = α := by
    have h := masses (p.distinct t ht) (p.best t ht)
    funext i
    unfold mass B
    rw [gauge_domain]
    exact congrFun h i
  have hp (i) : mass (r s) (B s) i ≠ 0 := by rw [m s hs];exact (p.pos i).ne'
  constructor
  · intro i
    rw [← mm]
    exact moment_differentiable g.1 g.2 hp (p.dr s hs) db i
  intro z c
  have D := mass_response g.1 g.2 hp (p.dr s hs) db
    (α:=α) (by filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht; exact m t ht) z c
  rw [mm,e] at D
  exact D

#print axioms gauge_domain
#print axioms gauge_differential
end WinterSlice
end
end

/- Source file Formal/Lean/WinterGraphArea.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

variable {a : W} {r : V → W} {b : V → ℝ} {i j : V}

def tip (a : W) (P : Gaps V W) (i j : V) (y : W) :=
  splice a (y,(P.versus i).level y j)

omit [Fintype V] [DecidableEq V] [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] in
theorem tip_cont (a : W) (P : Gaps V W) (i j : V) : Continuous (tip a P i j) := by
  unfold tip splice dropAxis Gaps.level graph
  fun_prop

omit [Nonempty V] [FiniteDimensional ℝ W] in
theorem density_meas (P : Gaps V W) (i j : V) : Measurable (P.faceDensity i j) := by
  have hc : Continuous (fun y => (P.versus i).level y j) :=
    (((P.versus i).slopeY j).continuous).add continuous_const
  unfold Gaps.faceDensity
  apply Measurable.div_const
  apply Measurable.mul
  · exact (measurable_gaussianPDFReal _ _).comp hc.measurable
  apply Finset.measurable_prod
  intro k _
  have g : Continuous (fun y => (P.versus i).score k y ((P.versus i).level y j)) := by
    unfold Gaps.score
    exact (((P.versus i).L k).continuous.add continuous_const).add
      (continuous_const.mul hc)
  apply Measurable.ite (measurableSet_le measurable_const g.measurable)
    measurable_const measurable_const

def layer (a : W) (P : Gaps V W) (i j : V) : Measure W :=
  ((stdGaussian W).withDensity (fun y => ENNReal.ofReal (P.faceDensity i j y))).map
    (tip a P i j)

omit [Nonempty V] in
theorem layer_integral (a : W) (P : Gaps V W) (i j : V) (f : W → ℝ)
    (hf : Measurable f) :
    (∫ x, f x ∂layer a P i j) =
       ∫ y, P.faceDensity i j y * f (tip a P i j y) ∂stdGaussian W := by
  rw [layer, integral_map (tip_cont a P i j).measurable.aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (density_meas P i j).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [ENNReal.toReal_ofReal (P.density_nonneg i j y),smul_eq_mul]

omit [Nonempty V] in
theorem layer_weight (a : W) (P : Gaps V W) (i j : V) :
    (layer a P i j).real univ = P.weight i j := by
  simpa only [integral_const, smul_eq_mul,mul_one,Gaps.weight] using
    layer_integral a P i j (fun _ => 1) measurable_const

omit [Nonempty V] in
theorem layer_tie (g : Good r a) (b : V → ℝ) (ne : i ≠ j) :
    ∀ᵐ x ∂layer a (frame a r b) i j, ⟪r i-r j,x⟫ + (b i-b j) = 0 := by
  let P := frame a r b
  have M : MeasurableSet {x : W | ⟪r i-r j,x⟫ + (b i-b j) = 0} :=
    measurableSet_eq_fun (by fun_prop) measurable_const
  apply (ae_map_iff (tip_cont a P i j).measurable.aemeasurable M).mpr
  apply ae_of_all
  intro y
  have n : (P.versus i).a j ≠ 0 := sub_ne_zero.mpr (g.2.ne ne)
  have e := (P.versus i).residual n y ((P.versus i).level y j)
  rw [Gaps.versus_score, sub_self,mul_zero] at e
  have A (l : V) : P.score l y ((P.versus i).level y j) =
      ⟪r l,tip a P i j y⟫ + b l := read a r b l (y,(P.versus i).level y j)
  rw [A,A] at e
  change ⟪r i-r j,tip a P i j y⟫ + (b i-b j) = 0
  rw [inner_sub_left]
  linarith

omit [Nonempty V] in
theorem layer_pairing (a : W) (r w z : V → W) (b d c : V → ℝ) (i j : V) :
    (∫ x, (⟪z i-z j,x⟫ + (c i-c j)) * (⟪w i-w j,x⟫ + (d i-d j))
        ∂layer a (frame a r b) i j) =
      ∫ y, (frame a r b).crossing (frame a z c) (frame a w d) i j y ∂stdGaussian W := by
  rw [layer_integral _ _ _ _ _ (by fun_prop)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  let P := frame a r b
  let q := (P.versus i).level y j
  have A (u : V → W) (e : V → ℝ) (l : V) :
      (frame a u e).score l y q = ⟪u l,tip a P i j y⟫ + e l := read a u e l (y,q)
  change P.faceDensity i j y * _ = P.crossing (frame a z c) (frame a w d) i j y
  simp only [Gaps.crossing,Gaps.faceDensity,← show q = (P.versus i).level y j from rfl,
    A,inner_sub_left]
  ring

#print axioms layer_integral
#print axioms layer_pairing
#print axioms layer_tie
#print axioms layer_weight
end WinterSlice
end
end

/- Source file Formal/Lean/WinterUnordered.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterStar
variable {E : Type} [Fintype E] {e f : E → V}

/- Count once the unordered pairs appearing twice in a double sum. -/
omit [Nonempty V] in
theorem unordered (L : Edges e f) (T : V → V → ℝ)
    (sym : ∀ i j, i ≠ j → T i j = T j i) :
    (1/2:ℝ) * (∑ i, ∑ j ∈ Finset.univ.erase i, T i j) =
       ∑ a, T (e a) (f a) := by
  let U (i : V) (a : E) :=
    (if e a = i then T (e a) (f a) else 0) +
    (if f a = i then T (e a) (f a) else 0)
  have he (i : V) : (∑ a, U i a) = ∑ j ∈ Finset.univ.erase i, T i j := by
    refine star_sum L i (T i) (U i) ?_ ?_ ?_
    · intro a h
      rw [← h]
      simp [U,Ne.symm (L.distinct a)]
    · intro a h
      rw [← h]
      simpa [U,L.distinct a] using sym (e a) (f a) (L.distinct a)
    · intro a h g
      simp [U,h,g]
  simp_rw [← he]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp [U,Finset.sum_add_distrib]
  ring

omit [Nonempty V] [BorelSpace W] in
theorem crossing_sym (P T Q : Gaps V W) (h : Function.Injective P.a)
    (i j : V) (ij : i ≠ j) :
    (∫ y, P.crossing T Q i j y ∂stdGaussian W) =
    (∫ y, P.crossing T Q j i y ∂stdGaussian W) := by
  apply integral_congr_ae
  apply ae_of_all
  intro y
  have hj : j ∈ Gaps.others i := Finset.mem_erase.mpr ⟨ij.symm, Finset.mem_univ _⟩
  have hi : i ∈ Gaps.others j := Finset.mem_erase.mpr ⟨ij, Finset.mem_univ _⟩
  rw [← P.pair_sum T Q h hj,← P.pair_sum T Q h hi, add_comm]

omit [Nonempty V] [BorelSpace W] in
theorem flux_sym (P : Gaps V W) (h : Function.Injective P.a)
    (z r : V → W) (i j : V) (_ij : i ≠ j) :
    P.weight i j * ⟪z i-z j, r i-r j⟫ =
    P.weight j i * ⟪z j-z i, r j-r i⟫ := by
  rw [P.weight_symm h i j, ← neg_sub (z i) (z j), ← neg_sub (r i) (r j),
    inner_neg_left,inner_neg_right, neg_neg]

#print axioms unordered
#print axioms crossing_sym
#print axioms flux_sym
end WinterSlice
end
end

/- Source file Formal/Lean/WinterSliceSheet.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterStar
variable {E : Type} [Fintype E] {e f : E → V}
variable {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ}
  {a : W} {s : ℝ} {d : V → ℝ} (p : Path α r b)

/-- A genuine sheet built from differentiability of the relative offsets alone.
Its interfaces are represented as Gaussian graph measures in a separating direction. -/
def graphSheet (hs : s ∈ I) (g : Good (r s) a)
    (diff : ∀ i j, HasDerivAt (fun t => b t i-b t j) (d i-d j) s)
    (L : Edges e f) : Sheet p s E where
  e := e
  f := f
  μ u := layer a (frame a (r s) (b s)) (e u) (f u)
  db := d
  dm i := deriv (fun t => M r b t i) s
  shift := diff
  moment_deriv i := ((gauge_differential p hs g diff).1 i).hasDerivAt
  tie u := layer_tie g (b s) (L.distinct u)
  neq := L.distinct
  response z c := by
    let P := frame a (r s) (b s)
    let T := frame a z c
    let Q := frame a (p.vel s) d
    rw [(gauge_differential p hs g diff).2 z c,
      unordered L _ (crossing_sym P T Q g.2)]
    exact Finset.sum_congr rfl fun u _ =>
      (layer_pairing a (r s) (p.vel s) z (b s) d c (e u) (f u)).symm
  flux z := by
    have H (i : V) : mass (r s) (b s) i ≠ 0 := by
      rw [masses (p.distinct s hs) (p.best s hs)]
      exact (p.pos i).ne'
    unfold M
    rw [measure_flux g H z,
      unordered L _ (flux_sym (frame a (r s) (b s)) g.2 z (r s))]
    simp only [layer_weight,edge]

omit [DecidableEq V] [Nonempty V] in
theorem list_edges (V : Type) [Fintype V] :
    ∃ (n : ℕ) (e f : Fin n → V), Edges e f := by
  let R := Fintype.equivFin V
  let S := {uv : V × V // R uv.1 < R uv.2}
  let l := (Fintype.equivFin S).symm
  let e (u : Fin (Fintype.card S)) := (l u).val.1
  let f (u : Fin (Fintype.card S)) := (l u).val.2
  have H (u) : R (e u) < R (f u) := (l u).property
  have allpairs (i j) (h : R i < R j) : ∃ u, e u = i ∧ f u = j := by
    obtain ⟨u,hu⟩ := l.surjective ⟨(i,j),h⟩
    exact ⟨u,by simp [e,f,hu]⟩
  have ort (i j) (h : R i < R j) (u) (x : e u = j ∧ f u = i) : False := by
    have c := H u
    rw [x.1,x.2] at c
    exact (not_lt.mpr h.le) c
  have pair (u v) (e₀ : e u = e v) (f₀ : f u = f v) : u = v :=
    l.injective (Subtype.ext (Prod.ext e₀ f₀))
  refine ⟨_,e,f,fun u t => (H u).ne (congrArg R t),?_⟩
  intro i j ij
  rcases lt_or_gt_of_ne (R.injective.ne ij) with h|h
  · obtain ⟨u,hu,hv⟩ := allpairs i j h
    refine ⟨u,Or.inl ⟨hu,hv⟩,fun v eq => ?_⟩
    rcases eq with ⟨x,y⟩|t
    · exact pair _ _ (x.trans hu.symm) (y.trans hv.symm)
    exact (ort i j h v t).elim
  obtain ⟨u,hu,hv⟩ := allpairs j i h
  refine ⟨u,Or.inr ⟨hu,hv⟩,fun v eq => ?_⟩
  rcases eq with t|⟨x,y⟩
  · exact (ort j i h v t).elim
  exact pair _ _ (x.trans hu.symm) (y.trans hv.symm)

theorem sheet_exists [Nontrivial W] (hs : s ∈ I)
    (diff : ∀ i j, HasDerivAt (fun t => b t i-b t j) (d i-d j) s) :
    ∃ (n : ℕ) (q : Sheet p s (Fin n)) (a : W), Good (r s) a ∧ Edges q.e q.f ∧
      (∀ u, q.μ u = layer a (frame a (r s) (b s)) (q.e u) (q.f u)) ∧ q.db = d := by
  obtain ⟨a,g⟩ := choose_axis (p.distinct s hs)
  obtain ⟨n,e,f,L⟩ := list_edges V
  exact ⟨n,graphSheet p hs g diff L,a,g,L,fun _ => rfl,rfl⟩

#print axioms graphSheet
#print axioms list_edges
#print axioms sheet_exists
end WinterSlice
end
end

/- Source file Formal/Lean/WinterHalf.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

variable {a n : W}

def hit (a n : W) (c : ℝ) (y : W) := (c - ⟪n,dropAxis a y⟫) / ⟪n,a⟫

def flat (a n : W) (c : ℝ) (y : W) := splice a (y,hit a n c y)

def half (n : W) (f : W → ℝ) (c : ℝ) : ℝ :=
  ∫ x, ({x : W | ⟪n,x⟫ ≤ c}).indicator f x ∂stdGaussian W

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem pdf_bound (x : ℝ) : ‖gaussianPDFReal 0 1 x‖ ≤ envelope 1 0 := by
  simpa [weighted] using weighted_le 1 0 x

theorem half_deriv_pos (ha : ‖a‖ = 1) (u : 0 < ⟪n,a⟫) (c : ℝ)
    (f : BoundedContinuousFunction W ℝ) :
    HasDerivAt (half n f)
      (∫ y, (gaussianPDFReal 0 1 (hit a n c y) / |⟪n,a⟫|) *
        f (flat a n c y) ∂stdGaussian W) c := by
  let g (t : ℝ) (x : W) := ({x : W | ⟪n,x⟫ ≤ t}).indicator (⇑f) x
  let G (t : ℝ) (z : W × ℝ) := g t (splice a z)
  let μ := (stdGaussian W).prod (gaussianReal 0 1)
  have hm (t : ℝ) : Measurable (g t) := f.continuous.measurable.indicator
    (measurableSet_le (by fun_prop) measurable_const)
  have hi (t : ℝ) : Integrable (G t) μ :=
    ((integrable_const ‖f‖).mono' ((hm t).comp
      (splice_meas a)).aestronglyMeasurable (ae_of_all _ fun z => by
      change ‖g t (splice a z)‖ ≤ ‖f‖
      exact (norm_indicator_le_norm_self _ _).trans (f.norm_coe_le_norm _)))
  let M (t : ℝ) (y : W) := ∫ q, G t (y,q) ∂gaussianReal 0 1
  have E : half n f = fun t => ∫ y, M t y ∂stdGaussian W := by
    funext t
    change (∫ x, g t x ∂stdGaussian W) = _
    rw [← splice_law ha, integral_map (splice_meas a).aemeasurable (hm t).aestronglyMeasurable,
      splice_law ha]
    exact integral_prod _ (hi t)
  let F (y : W) (q : ℝ) := gaussianPDFReal 0 1 q * f (splice a (y,q))
  have fc (y : W) : Continuous (F y) := by
    have hc := f.continuous
    unfold F gaussianPDFReal splice dropAxis
    fun_prop
  have fi (y : W) : Integrable (F y) := by
    refine ((integrable_gaussianPDFReal 0 1).mul_const ‖f‖).mono'
      (fc y).aestronglyMeasurable (ae_of_all _ fun q => ?_)
    rw [show F y q = _ from rfl, norm_mul, Real.norm_eq_abs (gaussianPDFReal _ _ _),
      abs_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (gaussianPDFReal_nonneg _ _ _)
  have fb (y : W) (q : ℝ) : ‖F y q‖ ≤ envelope 1 0 * ‖f‖ := by
    unfold F
    rw [norm_mul]
    exact mul_le_mul (pdf_bound q) (f.norm_coe_le_norm _) (norm_nonneg _) (envelope_nonneg 1 0)
  have m (y : W) (t : ℝ) :
      M t y = ∫ q, F y q * gate true (hit a n t y) q := by
    unfold M
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    apply integral_congr_ae
    apply ae_of_all
    intro q
    have e : q ≤ hit a n t y ↔ ⟪n,splice a (y,q)⟫ ≤ t := by
      rw [hit, le_div_iff₀ u, le_sub_iff_add_le', splice, inner_add_right, real_inner_smul_right]
    by_cases h : ⟪n,splice a (y,q)⟫ ≤ t <;>
      simp [F, G, g, indicator, gate, e, h]
  have changeM (y : W) (t : ℝ) :
      M t y - M c y = ∫ q, F y q * 1 *
        (gate true (hit a n t y) q - gate true (hit a n c y) q) := by
    have ig (v : ℝ) : Integrable (fun q => F y q * gate true v q) := by
      refine (fi y).norm.mono' ((fc y).measurable.mul
        (gate_meas true v)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (gate_small _ _ _)
    simp only [m, mul_one, mul_sub, integral_sub (ig _) (ig _)]
  rw [E]
  apply integrate_deriv (B:=fun _ => (envelope 1 0 * ‖f‖) / |⟪n,a⟫|)
    (Eventually.of_forall fun t => (hi t).integral_prod_left) _ (integrable_const _)
  · apply Eventually.of_forall
    intro t
    apply ae_of_all
    intro y
    rw [changeM]
    have h := sweep_bound (K:=fun _ => 1) true (hit a n c y) (hit a n t y)
      (by simpa using fi y : Integrable (fun q => F y q * 1)) (fb y) (fun _ => by simp)
    simp only [hit, ← sub_div, sub_sub_sub_cancel_right, abs_div] at h
    exact h.trans_eq (by ring)
  · apply ae_of_all
    intro y
    have d : HasDerivAt (fun t => hit a n t y) (1 / ⟪n,a⟫) c :=
      ((hasDerivAt_id' c).sub_const _).div_const _
    have h := sweep true d (fc y) (K:=fun _ _ => 1)
      (fun _ => by simpa using fi y) (Eventually.of_forall fun _ _ _ => rfl)
    simp_rw [← changeM] at h
    convert h.add_const (M c y) using 1
    · simp [M]
    · simp only [orient, ↓reduceIte, one_mul, F, flat, abs_of_pos u]
      ring

#print axioms half_deriv_pos

end WinterSlice
end
end

/- Source file Formal/Lean/WinterPlate.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

variable {a n : W}

theorem half_deriv (ha : ‖a‖ = 1) (u : ⟪n,a⟫ ≠ 0) (c : ℝ)
    (f : BoundedContinuousFunction W ℝ) :
    HasDerivAt (half n f)
      (∫ y, (gaussianPDFReal 0 1 (hit a n c y) / |⟪n,a⟫|) *
        f (flat a n c y) ∂stdGaussian W) c := by
  rcases u.lt_or_gt with h|h
  · have hn := half_deriv_pos (a:=-a) (n:=n) (by rwa [norm_neg])
      (by rwa [inner_neg_right, neg_pos]) c f
    convert hn using 1
    apply integral_congr_ae
    apply ae_of_all
    intro y
    have d : dropAxis (-a) y = dropAxis a y := by simp [dropAxis]
    have e : hit (-a) n c y = -hit a n c y := by simp [hit,d,div_neg]
    simp [flat,splice,d,e,gaussianPDFReal]
  exact half_deriv_pos ha h c f

def plate (a n : W) (c : ℝ) : Measure W :=
  ((stdGaussian W).withDensity (fun y =>
    ENNReal.ofReal (gaussianPDFReal 0 1 (hit a n c y) / |⟪n,a⟫|))).map (flat a n c)

omit [FiniteDimensional ℝ W] in
theorem hit_meas (a n : W) (c : ℝ) : Measurable (hit a n c) := by
  apply Continuous.measurable
  unfold hit dropAxis
  fun_prop

omit [FiniteDimensional ℝ W] in
theorem flat_meas (a n : W) (c : ℝ) : Measurable (flat a n c) :=
  (splice_meas a).comp (measurable_id.prodMk (hit_meas a n c))

instance plate_finite (a n : W) (c : ℝ) : IsFiniteMeasure (plate a n c) := by
  have ig : Integrable (fun y => gaussianPDFReal 0 1 (hit a n c y) / |⟪n,a⟫|)
      (stdGaussian W) :=
    ((integrable_const (envelope 1 0)).mono'
      ((measurable_gaussianPDFReal _ _).comp (hit_meas a n c)).aestronglyMeasurable
      (ae_of_all _ fun _ => pdf_bound _)).div_const _
  have := isFiniteMeasure_withDensity ig.lintegral_lt_top.ne
  unfold plate
  infer_instance

theorem plate_integral (a n : W) (c : ℝ) (f : W → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂plate a n c) =
      ∫ y, (gaussianPDFReal 0 1 (hit a n c y) / |⟪n,a⟫|) *
        f (flat a n c y) ∂stdGaussian W := by
  have m : Measurable (fun y => gaussianPDFReal 0 1 (hit a n c y) / |⟪n,a⟫|) :=
    ((measurable_gaussianPDFReal 0 1).comp (hit_meas a n c)).div_const |⟪n,a⟫|
  rw [plate, integral_map (flat_meas a n c).aemeasurable hf.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [ENNReal.toReal_ofReal
    (div_nonneg (gaussianPDFReal_nonneg _ _ _) (abs_nonneg _)),smul_eq_mul]

theorem plate_eq {v : W} (ha : ‖a‖ = 1) (u : ⟪n,a⟫ ≠ 0)
    (hv : ‖v‖ = 1) (w : ⟪n,v⟫ ≠ 0) (c : ℝ) :
    plate a n c = plate v n c := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [plate_integral _ _ _ _ f.continuous.measurable,
      plate_integral _ _ _ _ f.continuous.measurable]
  exact (half_deriv ha u c f).unique (half_deriv hv w c f)

#print axioms plate_eq

end WinterSlice
end
end

/- Source file Formal/Lean/WinterLayerPlate.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterCells

omit [Nonempty V] in
theorem finite_layer (a : W) (P : Gaps V W) (i j : V) :
    IsFiniteMeasure (layer a P i j) := by
  have ig : Integrable (P.faceDensity i j) (stdGaussian W) := by
    refine ((integrable_const (envelope 1 0 / |P.a i-P.a j|))).mono'
      (density_meas P i j).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    let q := (P.versus i).level y j
    have le : ‖(P.versus i).wins ((Gaps.others i).erase j) y q‖ ≤ 1 := by
      rw [Gaps.wins, norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun _ _ => by split <;> simp)
    rw [Gaps.faceDensity, norm_div, Real.norm_eq_abs |P.a i-P.a j|, abs_abs, norm_mul]
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (norm_nonneg _) le).trans (pdf_bound _)) (abs_nonneg _)
  have := isFiniteMeasure_withDensity ig.lintegral_lt_top.ne
  unfold layer
  infer_instance

variable {a : W} {r : V → W} {b : V → ℝ} {i j : V}

theorem layer_eq_plate (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j) :
    layer a (frame a r b) i j =
      (plate a (r j-r i) (b i-b j)).restrict {x | strictPair r b i j x} := by
  let P := frame a r b
  have inj : Function.Injective P.a := g.2
  have ne (k : V) (ki : k ≠ i) : (P.versus i).a k ≠ 0 :=
    sub_ne_zero.mpr (inj.ne ki.symm)
  have prob : ∀ k, P.probability k ≠ 0 := by
    intro k
    unfold P
    rw [frame_mass g.1]
    exact hp k
  have reg := P.regular_of_strict inj (P.strict_of_probability inj prob)
  have m : MeasurableSet {x | strictPair r b i j x} := by
    simpa only [LinearIsometry.id_apply,zero_add] using
      patch_measurable r b i j 0 (LinearIsometry.id : W →ₗᵢ[ℝ] W)
  have := finite_layer a (frame a r b) i j
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [layer_integral _ _ _ _ _ f.continuous.measurable,
    ← integral_indicator m, plate_integral _ _ _ _ (f.continuous.measurable.indicator m)]
  apply integral_congr_ae
  filter_upwards [transverse (Gaps.others i) (reg i)] with y hy
  let q := (P.versus i).level y j
  let x := splice a (y,q)
  have readq (k : V) : P.score k y q = ⟪r k,x⟫ + b k := read a r b k (y,q)
  have tie : ⟪r i,x⟫ + b i = ⟪r j,x⟫ + b j := by
    have et := (P.versus i).residual (ne j ij.symm) y q
    rw [Gaps.versus_score,readq,readq,show (P.versus i).level y j = q from rfl,
      sub_self,mul_zero,sub_eq_zero] at et
    exact et
  have d : ⟪r j-r i,a⟫ = -(P.a i-P.a j) := by
    rw [inner_sub_left, real_inner_comm a (r j), real_inner_comm a (r i), neg_sub]
    rfl
  have hq : hit a (r j-r i) (b i-b j) y = q := by
    have hn : ⟪r j-r i,a⟫ ≠ 0 := by rw [d]; exact neg_ne_zero.mpr (ne j ij.symm)
    rw [hit, div_eq_iff hn, inner_sub_left, inner_sub_left]
    simp only [x,splice,inner_add_right,real_inner_smul_right] at tie
    linarith
  have hx : flat a (r j-r i) (b i-b j) y = x := by rw [flat,hq]
  rw [hx,hq,d,abs_neg]
  change (gaussianPDFReal 0 1 q * (P.versus i).wins ((Gaps.others i).erase j) y q /
    |P.a i-P.a j|) * f x = _
  by_cases s : strictPair r b i j x
  · have one : (P.versus i).wins ((Gaps.others i).erase j) y q = 1 := by
      apply Finset.prod_eq_one
      intro k hk
      obtain ⟨kj,ki⟩ := Finset.mem_erase.mp hk
      rw [Gaps.versus_score,readq,readq, ite_eq_left]
      exact sub_nonneg.mpr (s.2 k (Finset.mem_erase.mp ki).1 kj).le
    rw [one,mul_one, indicator_of_mem (show x ∈ {x | strictPair r b i j x} from s)]
  have notstrict : ¬ ∀ k, k ≠ i → k ≠ j → ⟪r k,x⟫ + b k < ⟪r i,x⟫ + b i :=
    fun h => s ⟨tie,h⟩
  push Not at notstrict
  obtain ⟨k,ki,kj,le⟩ := notstrict
  have km : k ∈ Gaps.others i := Finset.mem_erase.mpr ⟨ki,Finset.mem_univ _⟩
  have jm : j ∈ Gaps.others i := Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ _⟩
  have lt : (P.versus i).score k y q < 0 := by
    apply lt_of_le_of_ne
    · rw [Gaps.versus_score,readq,readq]
      exact sub_nonpos.mpr le
    intro eq
    rw [(P.versus i).residual (ne k ki),mul_eq_zero] at eq
    exact kj (hy km jm (sub_eq_zero.mp (eq.resolve_left (ne k ki))).symm)
  have zero : (P.versus i).wins ((Gaps.others i).erase j) y q = 0 :=
    Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨kj,km⟩) (ite_eq_right (not_le.mpr lt))
  rw [zero, mul_zero, zero_div,zero_mul,indicator_of_notMem
    (show x ∉ {x | strictPair r b i j x} from s),mul_zero]

#print axioms layer_eq_plate

end WinterSlice
end
end

/- Source file Formal/Lean/WinterNormalPlate.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterRadial
variable {n : W}

def orth (n : W) := ‖n‖⁻¹ • n

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem orth_unit (hn : n ≠ 0) : ‖orth n‖ = 1 := by
  rw [orth,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem orth_length (hn : n ≠ 0) : ⟪n,orth n⟫ = ‖n‖ := by
  rw [orth,real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
    ← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn),one_mul]

omit [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem orth_drop (hn : n ≠ 0) (y : W) : ⟪n, dropAxis (orth n) y⟫ = 0 := by
  rw [dropAxis, inner_sub_right, real_inner_smul_right,orth_length hn,
    orth,real_inner_smul_left]
  have H := norm_ne_zero_iff.mpr hn
  field_simp
  ring

def extract (A : Plane W →ₗᵢ[ℝ] W) : W →L[ℝ] Plane W :=
  ContinuousLinearMap.adjoint A.toContinuousLinearMap

theorem extract_law (A : Plane W →ₗᵢ[ℝ] W) :
    (stdGaussian W).map (extract A) = stdGaussian (Plane W) := by
  apply Measure.ext_of_charFun
  funext t
  have E : charFun (stdGaussian W) (A t) = charFun (stdGaussian (Plane W)) t := by
    rw [charFun_stdGaussian,charFun_stdGaussian,A.norm_map]
  rw [← E,charFun_apply,charFun_apply,
      integral_map (extract A).continuous.measurable.aemeasurable (by fun_prop)]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  dsimp only
  rw [extract,ContinuousLinearMap.adjoint_inner_left]
  rfl

omit [MeasurableSpace W] [BorelSpace W] in
theorem extract_projection (hn : n ≠ 0) (A : Plane W →ₗᵢ[ℝ] W)
    (ran : ∀ x, (∃ z, A z = x) ↔ ⟪n,x⟫ = 0) (y : W) :
    A (extract A y) = dropAxis (orth n) y := by
  obtain ⟨z,hz⟩ := (ran _).mpr (orth_drop hn y)
  suffices extract A y = z by rw [this,hz]
  apply ext_inner_right ℝ
  intro t
  have h : ⟪n,A t⟫ = 0 := (ran _).mp ⟨t,rfl⟩
  rw [extract, ContinuousLinearMap.adjoint_inner_left, ← A.inner_map_map z t,
    hz, dropAxis, inner_sub_left, real_inner_smul_left, orth, real_inner_smul_left
      n (A t) _, h,mul_zero,mul_zero,sub_zero]
  rfl

theorem plate_standard {a : W} (ha : ‖a‖ = 1) (u : ⟪n,a⟫ ≠ 0)
    (hn : n ≠ 0) (c : ℝ) (A : Plane W →ₗᵢ[ℝ] W)
    (ran : ∀ x, (∃ z, A z = x) ↔ ⟪n,x⟫ = 0) (f : W → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂plate a n c) =
      ∫ z, (gaussianPDFReal 0 1 (c / ‖n‖) / ‖n‖) *
        f ((c / ‖n‖) • orth n + A z) ∂stdGaussian (Plane W) := by
  rw [plate_eq ha u (orth_unit hn) (by rw [orth_length hn]; exact norm_ne_zero_iff.mpr hn),
      plate_integral _ _ _ _ hf, ← extract_law A]
  have m : Measurable (fun z => gaussianPDFReal 0 1 (c / ‖n‖) / ‖n‖ *
      f ((c / ‖n‖) • orth n + A z)) :=
    measurable_const.mul (hf.comp (measurable_const.add A.continuous.measurable))
  rw [integral_map (extract A).continuous.measurable.aemeasurable m.aestronglyMeasurable]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [flat,splice,hit,orth_drop hn,sub_zero,orth_length hn,abs_norm,
    extract_projection hn A ran, add_comm]

#print axioms plate_standard
#print axioms extract_law

end WinterSlice
end
end

/- Source file Formal/Lean/WinterPlateTies.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterSlice Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCurtain
open WinterCells WinterWedge WinterLayer
set_option maxHeartbeats 1300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : V → W} {b : V → ℝ} {a : W} {i j : V}

omit [Fintype V] [DecidableEq V] [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] in
theorem axis_ne (g : Good r a) (ij : i ≠ j) : ⟪r j - r i,a⟫ ≠ 0 := by
  rw [real_inner_comm,inner_sub_right]
  exact sub_ne_zero.mpr (g.2.ne ij.symm)

theorem avoid (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j)
    (k : V) (ki : k ≠ i) (kj : k ≠ j) :
    ∀ᵐ x ∂plate a (r j-r i) (b i-b j), ⟪r k,x⟫ + b k ≠ ⟪r i,x⟫ + b i := by
  let P := frame a r b
  have inj : Function.Injective P.a := g.2
  have ne (k : V) (ki : k ≠ i) : (P.versus i).a k ≠ 0 :=
    sub_ne_zero.mpr (inj.ne ki.symm)
  have prob : ∀ k, P.probability k ≠ 0 := by
    intro k
    unfold P
    rw [frame_mass g.1]
    exact hp k
  have reg := P.regular_of_strict inj (P.strict_of_probability inj prob)
  unfold plate
  apply (ae_map_iff (flat_meas _ _ _).aemeasurable
    (measurableSet_eq_fun (by fun_prop) (by fun_prop)).compl).mpr
  rw [ae_withDensity_iff (by exact (((measurable_gaussianPDFReal 0 1).comp
    (hit_meas _ _ _)).div_const _).ennreal_ofReal)]
  filter_upwards [transverse (Gaps.others i) (reg i)] with y hy
  let q := (P.versus i).level y j
  let x := splice a (y,q)
  have readq (k : V) : P.score k y q = ⟪r k,x⟫ + b k := read a r b k (y,q)
  have tie : ⟪r i,x⟫ + b i = ⟪r j,x⟫ + b j := by
    have et := (P.versus i).residual (ne j ij.symm) y q
    rw [Gaps.versus_score,readq,readq,show (P.versus i).level y j = q from rfl,
      sub_self,mul_zero,sub_eq_zero] at et
    exact et
  have d : ⟪r j-r i,a⟫ = -(P.a i-P.a j) := by
    rw [inner_sub_left, real_inner_comm a (r j), real_inner_comm a (r i), neg_sub]
    rfl
  have hq : hit a (r j-r i) (b i-b j) y = q := by
    have hn : ⟪r j-r i,a⟫ ≠ 0 := by rw [d]; exact neg_ne_zero.mpr (ne j ij.symm)
    rw [hit, div_eq_iff hn, inner_sub_left, inner_sub_left]
    simp only [x,splice,inner_add_right,real_inner_smul_right] at tie
    linarith
  have hx : flat a (r j-r i) (b i-b j) y = x := by rw [flat,hq]
  have km : k ∈ Gaps.others i := Finset.mem_erase.mpr ⟨ki,Finset.mem_univ _⟩
  have jm : j ∈ Gaps.others i := Finset.mem_erase.mpr ⟨ij.symm,Finset.mem_univ _⟩
  intro _
  rw [hx]
  intro tie'
  have eq : (P.versus i).score k y q = 0 := by
    rw [Gaps.versus_score,readq,readq,tie',sub_self]
  rw [(P.versus i).residual (ne k ki),mul_eq_zero] at eq
  exact kj (hy km jm (sub_eq_zero.mp (eq.resolve_left (ne k ki))).symm)

def foot (r : V → W) (b : V → ℝ) (i j : V) (y : W) :=
  splice (orth (r j-r i)) (y,(b i-b j)/‖r j-r i‖)

omit [Fintype V] [DecidableEq V] [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] in
theorem foot_eq (ne : r j-r i ≠ 0) (b : V → ℝ) (y : W) :
    flat (orth (r j-r i)) (r j-r i) (b i-b j) y = foot r b i j y := by
  rw [flat,hit,orth_drop ne,sub_zero,orth_length ne]
  rfl

theorem transverse_foot (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j)
    (k : V) (ki : k ≠ i) (kj : k ≠ j) :
    ∀ᵐ y ∂stdGaussian W, ⟪r k,foot r b i j y⟫ + b k ≠ ⟪r i,foot r b i j y⟫ + b i := by
  let n := r j-r i
  have ne : n ≠ 0 := fun h => axis_ne g ij (by change ⟪n,a⟫ = 0; rw [h,inner_zero_left])
  have u : ⟪n,orth n⟫ ≠ 0 := by rw [orth_length ne]; exact norm_ne_zero_iff.mpr ne
  have H := avoid g hp ij k ki kj
  rw [plate_eq g.1 (axis_ne g ij) (orth_unit ne) u] at H
  have H' := ae_of_ae_map (flat_meas _ _ _).aemeasurable H
  rw [ae_withDensity_iff (by exact (((measurable_gaussianPDFReal 0 1).comp
    (hit_meas _ _ _)).div_const _).ennreal_ofReal)] at H'
  filter_upwards [H'] with y hy
  rw [← foot_eq ne]
  exact hy (ENNReal.ofReal_pos.mpr
    (div_pos (gaussianPDFReal_pos _ _ _ one_ne_zero) (abs_pos.mpr u))).ne'

#print axioms avoid
#print axioms transverse_foot
end WinterCurtain
end
end

/- Source file Formal/Lean/WinterPlateLaw.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterSlice Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCurtain
open WinterCells WinterWedge WinterLayer
set_option maxHeartbeats 1300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : V → W} {b : V → ℝ} {a : W} {i j : V}

def delta (r : V → W) (b : V → ℝ) (i j k : V) (y : W) :=
  (⟪r k,foot r b i j y⟫ + b k) - (⟪r i,foot r b i j y⟫ + b i)

def rest (i j : V) := (Finset.univ.erase i).erase j

def law (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j) : Law V W where
  K := rest i j
  μ := stdGaussian W
  finite := inferInstance
  a := delta r b i j
  b k _ := ⟪r k-r i,orth (r j-r i)⟫
  u _ := 0
  win y := {x | strictPair r b i j x}.indicator (1 : W → ℝ) (foot r b i j y)
  dichotomy := by
    have ne : r j-r i ≠ 0 := fun h => axis_ne g ij (by rw [h,inner_zero_left])
    have tr : ∀ᵐ y ∂stdGaussian W, ∀ k ∈ rest i j, delta r b i j k y ≠ 0 := by
      refine (rest i j).eventually_all.mpr fun k hk => ?_
      obtain ⟨kj,hk⟩ := Finset.mem_erase.mp hk
      exact (transverse_foot g hp ij k (Finset.mem_erase.mp hk).1 kj).mono
        fun _ h => sub_ne_zero.mpr h
    filter_upwards [tr] with y hy
    have tie : ⟪r i,foot r b i j y⟫ + b i = ⟪r j,foot r b i j y⟫ + b j := by
      have t : ⟪r j-r i,foot r b i j y⟫ = b i-b j := by
        rw [foot,splice,inner_add_right,orth_drop ne y,zero_add,real_inner_smul_right,
          orth_length ne,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ne)]
      rw [inner_sub_left] at t
      linarith
    by_cases win : strictPair r b i j (foot r b i j y)
    · refine Or.inl ⟨?_,indicator_of_mem win _⟩
      intro k hk
      obtain ⟨kj,hk⟩ := Finset.mem_erase.mp hk
      exact sub_neg.mpr (win.2 k (Finset.mem_erase.mp hk).1 kj)
    · refine Or.inr ⟨?_,indicator_of_notMem win _⟩
      by_contra! h
      refine win ⟨tie,fun k ki kj => ?_⟩
      have km : k ∈ rest i j := by simp [rest,ki,kj]
      exact sub_neg.mp (lt_of_le_of_ne (h k km) (hy k km))

theorem law_ma (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j) (k : V) :
    Measurable ((law g hp ij).a k) := by
  change Measurable (delta r b i j k)
  apply Continuous.measurable
  unfold delta foot splice dropAxis
  fun_prop

theorem law_mb (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j) (k : V) :
    Measurable ((law g hp ij).b k) := measurable_const

#print axioms law
#print axioms law_ma
#print axioms law_mb
end WinterCurtain
end
end

/- Source file Formal/Lean/WinterGaussianDensity.lean -/
section

/-!
Standard Gaussian density in all finite dimensions, including dimension zero.
First identify the product measure on rectangles. Transfer it to Euclidean space by
the volume preserving coordinate map, without assuming the integrand is integrable.
-/
open ProbabilityTheory MeasureTheory WithLp
noncomputable section
namespace WinterDensity
variable {n : ℕ}

def productPDF (u : Fin n → ℝ) : ℝ := ∏ i, gaussianPDFReal 0 1 (u i)

lemma productPDF_nonneg (u : Fin n → ℝ) : 0 ≤ productPDF u :=
  Finset.prod_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _)

lemma productPDF_eval (u : Fin n → ℝ) :
    productPDF u = (Real.sqrt (2*Real.pi))⁻¹ ^n *
      Real.exp (-(‖toLp 2 u‖^2)/2) := by
  simp [productPDF, gaussianPDFReal, Finset.prod_mul_distrib, ← Real.exp_sum,
    EuclideanSpace.real_norm_sq_eq, ← Finset.sum_div, Finset.sum_neg_distrib]

lemma productPDF_measurable :
    Measurable (productPDF (n := n)) := by
  simp_rw [show productPDF (n := n) =
    (fun u : Fin n → ℝ => (Real.sqrt (2*Real.pi))⁻¹ ^n *
      Real.exp (-(‖toLp 2 u‖^2)/2)) from funext productPDF_eval]
  fun_prop

theorem product_law :
    Measure.pi (fun _ : Fin n => gaussianReal 0 1) =
      volume.withDensity (fun u => ENNReal.ofReal (productPDF u)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),volume_pi,Measure.restrict_pi_pi]
  have hi : Integrable productPDF
      (Measure.pi fun i : Fin n => (volume : Measure ℝ).restrict (s i)) :=
    Integrable.fintype_prod (f := fun _ => gaussianPDFReal 0 1)
      (fun _ => (integrable_gaussianPDFReal _ _).restrict)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ productPDF_nonneg)]
  unfold productPDF
  rw [integral_fintype_prod_eq_prod (fun _ : Fin n => gaussianPDFReal 0 1),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (gaussianPDFReal_nonneg _ _))]
  exact Finset.prod_congr rfl fun _ _ => (gaussianReal_apply_eq_integral 0 one_ne_zero _).symm
#print axioms product_law

theorem evaluate_all (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin n))) =
       ∫ u, ((Real.sqrt (2*Real.pi))⁻¹ ^n * Real.exp (-(‖u‖^2)/2)) * f u := by
  let e := MeasurableEquiv.toLp 2 (Fin n → ℝ)
  rw [← map_pi_eq_stdGaussian,product_law]
  change (∫ u, f u ∂Measure.map e _) = _
  rw [integral_map_equiv,
    integral_withDensity_eq_integral_toReal_smul productPDF_measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
    ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  exact ae_of_all _ fun u => by
    dsimp only
    rw [ENNReal.toReal_ofReal (productPDF_nonneg u), productPDF_eval]; rfl
#print axioms evaluate_all

theorem evaluate (f : EuclideanSpace ℝ (Fin n) → ℝ) (_hf : Measurable f) :
    (∫ u, f u ∂stdGaussian (EuclideanSpace ℝ (Fin n))) =
       ∫ u, ((Real.sqrt (2*Real.pi))⁻¹ ^n * Real.exp (-(‖u‖^2)/2)) * f u :=
  evaluate_all f
#print axioms evaluate
end WinterDensity
end
end

/- Source file Formal/Lean/WinterPlateVolume.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterRadial
variable {n : W}

omit [MeasurableSpace W] [BorelSpace W] in
theorem orth_scale (hn : n ≠ 0) (A : Plane W →ₗᵢ[ℝ] W)
    (ran : ∀ x, (∃ z, A z = x) ↔ ⟪n,x⟫ = 0) (t : ℝ) (z : Plane W) :
    ((Real.sqrt (2*Real.pi))⁻¹ ^ (Module.finrank ℝ W - 1) * Real.exp (-(‖z‖^2)/2)) *
      gaussianPDFReal 0 1 t =
    scaleFactor W * Real.exp (-(‖t • orth n + A z‖^2)/2) := by
  have : Nontrivial W := ⟨n,0,hn⟩
  have dim : 1 ≤ Module.finrank ℝ W := Module.finrank_pos
  have h : ⟪orth n,A z⟫ = 0 := by
    rw [orth,real_inner_smul_left,(ran _).mp ⟨z,rfl⟩,mul_zero]
  have e : ‖t • orth n + A z‖^2 = t^2 + ‖z‖^2 := by
    rw [norm_add_sq_real, norm_smul, orth_unit hn, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left,h,mul_zero,mul_zero,add_zero,A.norm_map]
  have k := pow_succ (Real.sqrt (2*Real.pi))⁻¹ (Module.finrank ℝ W - 1)
  rw [Nat.sub_add_cancel dim] at k
  rw [e,scaleFactor,k,show -(t^2+‖z‖^2) / 2 = -(‖z‖^2)/2 + -(t^2)/2 by ring,Real.exp_add]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  ring

theorem plate_volume {a : W} (ha : ‖a‖ = 1) (u : ⟪n,a⟫ ≠ 0)
    (hn : n ≠ 0) (c : ℝ) (A : Plane W →ₗᵢ[ℝ] W)
    (ran : ∀ x, (∃ z, A z = x) ↔ ⟪n,x⟫ = 0) (f : W → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂plate a n c) =
      (∫ z, f ((c / ‖n‖) • orth n + A z) *
        (scaleFactor W * Real.exp (-(‖(c / ‖n‖) • orth n + A z‖^2)/2))) / ‖n‖ := by
  rw [plate_standard ha u hn c A ran f hf, WinterDensity.evaluate_all, ← integral_div]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  dsimp only
  rw [← orth_scale hn A ran]
  ring

#print axioms plate_volume

end WinterSlice
end
end

/- Source file Formal/Lean/WinterSheetArea.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterSlice
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterRadial WinterCells WinterStar
variable {a : W} {i j : V}

theorem layer_eq_area {r : V → W} {b : V → ℝ} {μ : V → V → Measure W}
    (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j)
    (surf : Area r b (fun x => scaleFactor W * Real.exp (-(‖x‖^2)/2)) μ)
    (hf : IsFiniteMeasure (μ i j)) :
    layer a (frame a r b) i j = μ i j := by
  let n := r j-r i
  have ha : ⟪n,a⟫ ≠ 0 := by
    unfold n
    rw [real_inner_comm, inner_sub_right]
    exact sub_ne_zero.mpr (g.2.ne ij.symm)
  have hn : n ≠ 0 := by intro h; rw [h,inner_zero_left] at ha; exact ha rfl
  obtain ⟨A,ran⟩ := area_chart hn
  let p := ((b i - b j) / ‖n‖) • orth n
  have tie : ⟪r i,p⟫ + b i = ⟪r j,p⟫ + b j := by
    have e : ⟪r j-r i,p⟫ = b i-b j := by
      change ⟪n,((b i - b j) / ‖n‖) • orth n⟫ = _
      rw [real_inner_smul_right,orth_length hn,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)]
    rw [inner_sub_left] at e
    linarith
  have m : MeasurableSet {x | strictPair r b i j x} := by
    simpa only [LinearIsometry.id_apply,zero_add] using
      patch_measurable r b i j 0 (LinearIsometry.id : W →ₗᵢ[ℝ] W)
  rw [layer_eq_plate g hp ij]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [← integral_indicator m, plate_volume g.1 ha hn _ A ran _
      (f.continuous.measurable.indicator m),surf.chart i j ij p tie A ran f f.continuous,
      ← integral_indicator (patch_measurable r b i j p A)]
  apply congrArg (· / ‖n‖)
  apply integral_congr_ae
  apply ae_of_all
  intro y
  by_cases h : strictPair r b i j (p + A y) <;> simp [indicator,
    ← show p = ((b i-b j) / ‖n‖) • orth n from rfl,h]

variable {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ} {s : ℝ}
  (p : Path α r b) (hs : s ∈ I)

theorem layer_eq_surfaces (g : Good (r s) a) (ij : i ≠ j) :
    layer a (frame a (r s) (b s)) i j = surfaces p hs i j := by
  have hp (k : V) : mass (r s) (b s) k ≠ 0 := by
    rw [masses (p.distinct s hs) (p.best s hs)]
    exact (p.pos k).ne'
  exact layer_eq_area g hp ij (measures_exist p hs).choose_spec.1
    ((measures_exist p hs).choose_spec.2.1 i j)

theorem matched [Nontrivial W] {d : V → ℝ}
    (diff : ∀ i j, HasDerivAt (fun t => b t i-b t j) (d i-d j) s) :
    ∃ (n : ℕ) (q : Sheet p s (Fin n)), Edges q.e q.f ∧
      (∀ u, q.μ u = surfaces p hs (q.e u) (q.f u)) ∧ q.db = d := by
  obtain ⟨n,q,a,g,L,eq,hdb⟩ := sheet_exists p hs diff
  exact ⟨n,q,L,fun u => (eq u).trans (layer_eq_surfaces p hs g (L.distinct u)),hdb⟩

#print axioms layer_eq_area
#print axioms layer_eq_surfaces
#print axioms matched

end WinterSlice
end
end
