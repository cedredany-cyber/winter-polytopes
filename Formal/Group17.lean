module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group16
public import Formal.Group15
public import Formal.Group14
public import Formal.Group13
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/- Source file Formal/Lean/WinterPlateSurface.lean -/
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

omit [Fintype V] [DecidableEq V] [Nonempty V] [FiniteDimensional ℝ W] [MeasurableSpace W]
    [BorelSpace W] in
theorem nonzero (g : Good r a) (ij : i ≠ j) : 0 < ‖r j-r i‖ :=
  norm_pos_iff.mpr fun h => axis_ne g ij (by rw [h,inner_zero_left])

theorem tested (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j) (f : W → ℝ) (hf : Continuous f) :
    (∫ x, f x ∂layer a (frame a r b) i j) =
    (∫ y, φ ((b i-b j)/‖r j-r i‖) *
      f (splice (orth (r j-r i)) (y,(b i-b j)/‖r j-r i‖)) * (law g hp ij).win y
      ∂(law g hp ij).μ) / ‖r j-r i‖ := by
  have hn := nonzero g ij
  have ne := norm_pos_iff.mp hn
  have u : ⟪r j-r i,orth (r j-r i)⟫ ≠ 0 := by rw [orth_length ne]; exact hn.ne'
  have m : MeasurableSet {x | strictPair r b i j x} := by
    simpa only [LinearIsometry.id_apply,zero_add] using
      patch_measurable r b i j 0 (LinearIsometry.id : W →ₗᵢ[ℝ] W)
  rw [layer_eq_plate g hp ij,plate_eq g.1 (axis_ne g ij) (orth_unit ne) u,
    ← integral_indicator m,plate_integral _ _ _ _ (hf.measurable.indicator m),
    ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [foot_eq ne b y,hit,orth_drop ne,sub_zero,orth_length ne,abs_of_pos hn]
  change _ = (φ ((b i-b j)/‖r j-r i‖) * f (foot r b i j y) *
    ({x | strictPair r b i j x}.indicator (1 : W → ℝ) (foot r b i j y))) / ‖r j-r i‖
  by_cases w : strictPair r b i j (foot r b i j y)
  · rw [indicator_of_mem w,indicator_of_mem w,Pi.one_apply]; ring
  · rw [indicator_of_notMem w,indicator_of_notMem w]; ring

#print axioms tested
end WinterCurtain
end
end

/- Source file Formal/Lean/WinterNormalMeasure.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterWedge WinterLayer WinterSlice
open scoped RealInnerProductSpace
noncomputable section
namespace WinterNormal
set_option maxHeartbeats 1300000

variable {V W : Type} [MeasurableSpace W]

def base (L : Law V W) := L.μ.prod (gaussianReal 0 1)

def weight (L : Law V W) (l c : ℝ) (n : ℕ) (u : W × ℝ) :=
  rate n * pair L l c n u.1 u.2

theorem measurable_weight (L : Law V W) (l c : ℝ)
    (ma : ∀ k, Measurable (L.a k)) (mb : ∀ k, Measurable (L.b k)) (n : ℕ) :
    Measurable (weight L l c n) := by
  unfold weight pair
  fun_prop

theorem weight_nonneg (L : Law V W) (l c : ℝ) (n : ℕ) (u : W × ℝ) :
    0 ≤ weight L l c n u := by
  have := hrate n
  unfold weight pair
  positivity

theorem weight_norm (L : Law V W) (l c : ℝ) (n : ℕ) (u : W × ℝ) :
    ‖weight L l c n u‖ ≤ rate n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (weight_nonneg _ _ _ _ _)]
  unfold weight
  apply mul_le_of_le_one_right (hrate n).le
  unfold pair
  generalize Real.exp (rate n*l*(u.2-c)) = x
  have h : 0 ≤ ∑ k ∈ L.K, Real.exp (rate n*(L.a k u.1 + L.b k u.1 * (u.2-c))) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  generalize (∑ k ∈ L.K, Real.exp (rate n*(L.a k u.1 + L.b k u.1 * (u.2-c)))) = y at *
  by_cases hx : 0 < x
  · rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (x+y)]
  · exact (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hx) (sq_nonneg _)).trans zero_le_one

def layers (L : Law V W) (l c : ℝ) (n : ℕ) :=
  (base L).withDensity (fun u => ENNReal.ofReal (weight L l c n u))

theorem layers_finite (L : Law V W) (l c : ℝ)
    (ma : ∀ k, Measurable (L.a k)) (mb : ∀ k, Measurable (L.b k)) (n : ℕ) :
    IsFiniteMeasure (layers L l c n) := by
  let _ := L.finite
  have it : Integrable (weight L l c n) (base L) :=
    (integrable_const (rate n) (μ:=L.μ.prod (gaussianReal 0 1))).mono'
      (measurable_weight L l c ma mb n).aestronglyMeasurable
      (.of_forall (weight_norm L l c n))
  exact isFiniteMeasure_withDensity_ofReal it.hasFiniteIntegral

theorem layers_integrable (L : Law V W) (l c : ℝ)
    (ma : ∀ k, Measurable (L.a k)) (mb : ∀ k, Measurable (L.b k)) (n : ℕ)
    (g : W × ℝ → ℝ) :
    Integrable g (layers L l c n) ↔ Integrable (fun u => g u * weight L l c n u) (base L) := by
  rw [layers,integrable_withDensity_iff (measurable_weight L l c ma mb n).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_nonneg _ _ _ _ _)]

theorem layers_integral (L : Law V W) (l c : ℝ)
    (ma : ∀ k, Measurable (L.a k)) (mb : ∀ k, Measurable (L.b k)) (n : ℕ)
    (g : W × ℝ → ℝ) :
    (∫ u, g u ∂layers L l c n) = ∫ u, g u * weight L l c n u ∂base L := by
  rw [layers,integral_withDensity_eq_integral_toReal_smul
    (measurable_weight L l c ma mb n).ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (weight_nonneg _ _ _ _ _),smul_eq_mul,mul_comm]

variable [NormedAddCommGroup W] [InnerProductSpace ℝ W] [BorelSpace W]

def regularized (L : Law V W) (a : W) (l c : ℝ) (n : ℕ) :=
  (layers L l c n).map (splice a)

theorem volume_eq (L : Law V W) (a : W) (l c : ℝ)
    (ma : ∀ k, Measurable (L.a k)) (mb : ∀ k, Measurable (L.b k)) (n : ℕ)
    (f : W → ℝ) (hf : Continuous f) (hi : Integrable f (regularized L a l c n)) :
    (∫ x, f x ∂regularized L a l c n) =
      rate n * ∫ y, ∫ t, f (splice a (y,t)) * pair L l c n y t ∂gaussianReal 0 1 ∂L.μ := by
  let _ := L.finite
  let g := f ∘ splice a
  have ig : Integrable g (layers L l c n) := hi.comp_measurable (splice_meas a)
  have ih := (layers_integrable L l c ma mb n g).mp ig
  rw [regularized,integral_map (splice_meas a).aemeasurable hf.aestronglyMeasurable]
  change (∫ u, g u ∂layers L l c n) = _
  rw [layers_integral L l c ma mb n g,base, integral_prod _ ih, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  simp only [weight,g,Function.comp_apply]
  ring

#print axioms layers_finite
#print axioms layers_integrable
#print axioms volume_eq
end WinterNormal
end
end

/- Source file Formal/Lean/WinterNormalChart.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterWedge WinterLayer WinterSlice
  WinterInterface
open scoped RealInnerProductSpace
noncomputable section
namespace WinterNormal
set_option maxHeartbeats 1300000

variable {V W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]
    {a : W} {l : ℝ} {μ : Measure W}

theorem integrable_regularized (L : Law V W) (l c : ℝ)
    (ha : ‖a‖ = 1) (law : L.μ = stdGaussian W)
    (ma : ∀ k, Measurable (L.a k)) (mb : ∀ k, Measurable (L.b k)) (n : ℕ)
    {f : W → ℝ} (hf : Measurable f) (hi : Integrable f (stdGaussian W)) :
    Integrable f (regularized L a l c n) := by
  have ig : Integrable (f ∘ splice a) (base L) := by
    rw [base,law]
    rw [←splice_law ha] at hi
    exact hi.comp_measurable (splice_meas a)
  rw [regularized,integrable_map_measure hf.aestronglyMeasurable (splice_meas a).aemeasurable,
    layers_integrable L l c ma mb n]
  exact ig.mul_bdd (measurable_weight L l c ma mb n).aestronglyMeasurable
    (.of_forall (weight_norm L l c n))

def chart (L : Law V W) (c : ℝ) (hl : 0 < l) (_ha : ‖a‖ = 1) (law : L.μ = stdGaussian W)
    (ma : ∀ k, Measurable (L.a k)) (mb : ∀ k, Measurable (L.b k)) (fin : IsFiniteMeasure μ)
    (surf : ∀ f : W → ℝ, Continuous f →
      (∫ x, f x ∂μ) = (∫ y, φ c * f (splice a (y,c)) * L.win y ∂L.μ) / l) :
    Chart V W μ where
  ν := regularized L a l c
  fin := fin
  finite := fun n => by
    let _ := layers_finite L l c ma mb n
    unfold regularized
    infer_instance
  L := L
  ma := ma
  mb := mb
  l := l
  c := c
  pos := hl
  chart := fun y t => splice a (y,t)
  measurable := splice_meas a
  cont := fun y => by unfold splice dropAxis; fun_prop
  volume_eq := fun n f hf hi => by
    simpa only [law] using volume_eq L a l c ma mb n f hf hi
  surface_eq := surf

omit [BorelSpace W] [MeasurableSpace W] [FiniteDimensional ℝ W] in
theorem splice_norm (ha : ‖a‖ = 1) (y : W) (t : ℝ) :
    ‖splice a (y,t)‖^2 ≤ ‖y‖^2 + t^2 := by
  have h : ⟪dropAxis a y,a⟫ = 0 := by
    rw [dropAxis,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      ha,real_inner_comm y a]
    ring
  have k : ‖dropAxis a y‖^2 + ⟪a,y⟫^2 = ‖y‖^2 := by
    rw [dropAxis,norm_sub_sq_real,norm_smul,ha,mul_one,Real.norm_eq_abs,sq_abs,
      real_inner_smul_right,real_inner_comm y a]
    ring
  change ‖dropAxis a y+t • a‖^2 ≤ _
  rw [norm_add_sq_real,real_inner_smul_right,h,norm_smul,ha,mul_one,Real.norm_eq_abs,sq_abs]
  linarith [sq_nonneg ⟪a,y⟫]

omit [BorelSpace W] [MeasurableSpace W] [FiniteDimensional ℝ W] in
theorem envelope (ha : ‖a‖ = 1) (y : W) (t : ℝ) :
    ‖φ t * (1+‖splice a (y,t)‖^2)‖ ≤ (Real.sqrt (2*Real.pi))⁻¹ * (3+‖y‖^2) := by
  have e : 1 ≤ Real.exp (t^2/2) := Real.one_le_exp_iff.mpr (by positivity)
  have f : t^2 ≤ 2*Real.exp (t^2/2) := by linarith [Real.add_one_le_exp (t^2/2)]
  have g : 1+‖splice a (y,t)‖^2 ≤ (3+‖y‖^2)*Real.exp (t^2/2) := by
    nlinarith [splice_norm ha y t, mul_le_mul_of_nonneg_left e (sq_nonneg ‖y‖)]
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) (by positivity))]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,neg_div,Real.exp_neg]
  rw [mul_assoc, ←div_eq_inv_mul _ (Real.exp (t^2/2))]
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.exp_pos _)).mpr g) (by positivity)

theorem admissible (L : Law V W) (c : ℝ) (hl : 0 < l) (ha : ‖a‖ = 1)
    (law : L.μ = stdGaussian W) (ma : ∀ k, Measurable (L.a k)) (mb : ∀ k, Measurable (L.b k))
    (fin : IsFiniteMeasure μ)
    (surf : ∀ f : W → ℝ, Continuous f →
      (∫ x, f x ∂μ) = (∫ y, φ c * f (splice a (y,c)) * L.win y ∂L.μ) / l) :
    Admissible (chart L c hl ha law ma mb fin surf) (fun x => 1+‖x‖^2) := by
  have h : MemLp id 2 (stdGaussian W) := IsGaussian.memLp_two_id
  have s : Integrable (fun y : W => ‖y‖^2) (stdGaussian W) :=
    h.norm.integrable_sq
  refine ⟨fun n => integrable_regularized L l c ha law ma mb n (by fun_prop)
      ((integrable_const _).add s), fun y => (Real.sqrt (2*Real.pi))⁻¹ * (3+‖y‖^2),?_,
      .of_forall fun y t => envelope ha y t⟩
  change Integrable _ L.μ
  rw [law]
  exact ((integrable_const _).add s).const_mul _

#print axioms chart
#print axioms admissible
end WinterNormal
end
end

/- Source file Formal/Lean/WinterPair.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterPair
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterStar WinterCells WinterInterface
variable {E : Type}

def S (e f : E → V) (r : V → W) (b : V → ℝ) (u : E) (x : W) :=
  ⟪r (e u) + r (f u),x⟫ + (b (e u) + b (f u))

def z (e f : E → V) (r : V → W) (b : V → ℝ) (u : E) :=
  (-(b (e u) - b (f u)) / ‖r (e u)-r (f u)‖^2) • (r (e u)-r (f u))

section
omit [Fintype V] [DecidableEq V] [Nonempty V] [MeasurableSpace W] [BorelSpace W]
  [FiniteDimensional ℝ W]

theorem smooth (e f : E → V) (r : V → W) (b : V → ℝ) (u : E) :
    ContDiff ℝ 1 (S e f r b u) :=
  (innerSL ℝ (r (e u) + r (f u))).contDiff.add contDiff_const

theorem bounded (e f : E → V) (r : V → W) (b : V → ℝ) (u : E) :
    ∃ M, ∀ x, ‖fderiv ℝ (S e f r b u) x‖ ≤ M := by
  refine ⟨‖innerSL ℝ (r (e u) + r (f u))‖,?_⟩
  intro x
  have H : fderiv ℝ (S e f r b u) x = innerSL ℝ (r (e u) + r (f u)) :=
    ((innerSL ℝ (r (e u) + r (f u))).hasFDerivAt.add_const (b (e u) + b (f u))).fderiv
  rw [H]

variable {r : V → W} {b : V → ℝ} {e f : E → V} {u : E} {x : W}

theorem projection (h : strictPair r b (e u) (f u) x) :
    project (edge e f r) (z e f r b) u x = x := by
  have e₀ : ⟪r (e u)-r (f u),x⟫ = -(b (e u)-b (f u)) := by
    rw [inner_sub_left]
    linarith [h.1]
  rw [project,tang_apply,edge,z,e₀,sub_add_cancel]

theorem winner (L : Edges e f) (h : strictPair r b (e u) (f u) x) :
    WinterTangential.wins (S e f r b) u x := by
  let t (i : V) := ⟪r i,x⟫ + b i
  have tie : t (e u) = t (f u) := h.1
  have ge (i : V) : t i ≤ t (e u) := by
    by_cases ei : i = e u
    · rw [ei]
    by_cases fi : i = f u
    · rw [fi,tie]
    exact (h.2 i ei fi).le
  have eq (i : V) (hs : t i = t (e u)) : i = e u ∨ i = f u := by
    by_contra! hne
    exact (h.2 i hne.1 hne.2).ne hs
  have readS (v : E) : S e f r b v x = t (e v) + t (f v) := by
    unfold S t
    rw [inner_add_left]
    ring
  intro v ne
  rw [readS,readS,← tie]
  by_contra! H
  have ev := eq (e v) (by linarith [ge (e v),ge (f v)])
  have fv := eq (f v) (by linarith [ge (e v),ge (f v)])
  have hv : (e v = e u ∧ f v = f u) ∨ (e v = f u ∧ f v = e u) := by
    rcases ev with e₁ | e₂ <;> rcases fv with f₁ | f₂
    · exact (L.distinct v (e₁.trans f₁.symm)).elim
    · exact Or.inl ⟨e₁,f₂⟩
    · exact Or.inr ⟨e₂,f₁⟩
    exact (L.distinct v (e₂.trans f₂.symm)).elim
  exact ne ((L.once (e u) (f u) (L.distinct u)).unique hv (Or.inl ⟨rfl,rfl⟩))

end

variable {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ} {s : ℝ}

omit [DecidableEq V] in
theorem good (p : Path α r b) (hs : s ∈ I) {e f : E → V} (L : Edges e f) (u : E) :
    ∀ᵐ x ∂surfaces p hs (e u) (f u), WinterTangential.wins (S e f (r s) (b s)) u x ∧
      project (edge e f (r s)) (z e f (r s) (b s)) u x = x := by
  have H : ∀ᵐ x ∂surfaces p hs (e u) (f u), strictPair (r s) (b s) (e u) (f u) x :=
    (measures_exist p hs).choose_spec.1.support _ _ (L.distinct u)
  exact H.mono fun _ hx => ⟨winner L hx, projection hx⟩

#print axioms smooth
#print axioms bounded
#print axioms good

end WinterPair
end
end

/- Source file Formal/Lean/WinterGrowth.lean -/
section

/-!
Quadratic domination of the affine tests and their full gradient energies.
All constants may depend on the fixed cutoff index m. They are uniform in
the layer index n, as required by the order of the two limits.
-/
open MeasureTheory WinterInterface WinterTangential WinterBounds
open scoped RealInnerProductSpace
noncomputable section
namespace WinterGrowth

variable {X U : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U]

def Major (f : X → U) : Prop := ∃ k : ℝ, ∀ x, ‖f x‖ ≤ k * (1 + ‖x‖)

variable {u v : X → U} {f g : X → ℝ}

omit [NormedSpace ℝ X] in
lemma Major.bounded (hu : ∃ M, ∀ x, ‖u x‖ ≤ M) : Major u := by
  obtain ⟨M,hM⟩ := hu
  refine ⟨M,fun x => (hM x).trans ?_⟩
  exact le_mul_of_one_le_right ((norm_nonneg _).trans (hM x))
    (le_add_of_nonneg_right (norm_nonneg _))

omit [NormedSpace ℝ X] in
lemma Major.add (hu : Major u) (hv : Major v) : Major (fun x => u x + v x) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a+b, fun x => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha x) (hb x))

omit [NormedSpace ℝ X] in
lemma Major.sub (hu : Major u) (hv : Major v) : Major (fun x => u x - v x) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hv
  refine ⟨a+b, fun x => ?_⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ha x) (hb x))

omit [NormedSpace ℝ X] in
lemma Major.smul [NormedSpace ℝ U] (hu : Major u)
    (hf : ∃ M, ∀ x, ‖f x‖ ≤ M) : Major (fun x => f x • u x) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hf
  refine ⟨b*a, fun x => ?_⟩
  rw [norm_smul,mul_assoc]
  exact mul_le_mul (hb x) (ha x) (norm_nonneg _) ((norm_nonneg _).trans (hb x))

omit [NormedSpace ℝ X] in
lemma Major.action [NormedSpace ℝ U] (hf : Major f)
    (hu : ∃ M, ∀ x, ‖u x‖ ≤ M) : Major (fun x => f x • u x) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨b,hb⟩ := hf
  refine ⟨a*b, fun x => ?_⟩
  rw [norm_smul,mul_comm,mul_assoc]
  exact mul_le_mul (ha x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (ha x))

structure Tame (f : X → ℝ) : Prop where
  smooth : ContDiff ℝ 1 f
  val : Major f
  grad : Major (fderiv ℝ f)

namespace Tame

lemma d (hf : Tame f) (x : X) :
    HasFDerivAt f (fderiv ℝ f x) x := (hf.smooth.differentiable one_ne_zero x).hasFDerivAt

lemma add (hf : Tame f) (hg : Tame g) : Tame (fun x => f x + g x) := by
  refine ⟨hf.smooth.add hg.smooth,hf.val.add hg.val,?_⟩
  convert hf.grad.add hg.grad using 1
  exact funext fun x => ((hf.d x).fun_add (hg.d x)).fderiv

lemma sub (hf : Tame f) (hg : Tame g) : Tame (fun x => f x - g x) := by
  refine ⟨hf.smooth.sub hg.smooth,hf.val.sub hg.val,?_⟩
  convert hf.grad.sub hg.grad using 1
  exact funext fun x => ((hf.d x).fun_sub (hg.d x)).fderiv

lemma mul (hf : Bounded f) (hg : Tame g) : Tame (fun x => f x * g x) := by
  refine ⟨hf.smooth.mul hg.smooth, hg.val.smul hf.val, ?_⟩
  convert (hg.grad.smul hf.val).add (hg.val.action hf.grad) using 1
  exact funext fun x => ((hf.d x).fun_mul (hg.d x)).fderiv

lemma affine (L : X →L[ℝ] ℝ) (b : ℝ) : Tame (fun x => L x + b) := by
  have hc : Major (fun _ : X => b) := Major.bounded ⟨‖b‖,fun _ => le_rfl⟩
  have hl : Major L := by
    refine ⟨‖L‖,fun x => (L.le_opNorm x).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
  refine ⟨L.contDiff.add contDiff_const, hl.add hc, Major.bounded ⟨‖L‖,fun x => ?_⟩⟩
  rw [(L.hasFDerivAt.add_const b).fderiv]

lemma sum {E : Type} (s : Finset E) (u : E → X → ℝ) (hu : ∀ a, Tame (u a)) :
    Tame (fun x => ∑ a ∈ s, u a x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using affine (0 : X →L[ℝ] ℝ) 0
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hu a).add ih
#print axioms affine
#print axioms mul
#print axioms sum
end Tame

variable {V Y : Type} [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] {μ : Measure X} {A : Chart V Y μ}

omit [NormedSpace ℝ X] in
theorem Major.admissible (hu : Major u) (cu : Continuous u)
    (H : Admissible A (fun x => 1 + ‖x‖^2)) :
    Admissible A (fun x => ‖u x‖^2) := by
  obtain ⟨k,hk⟩ := hu
  refine lower (cu.norm.pow _) (WinterCenter.mul H (k^2*2)) ?_
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hk x) 2).trans (le_trans ?_ (le_abs_self _))
  rw [mul_pow,mul_comm (1 + ‖x‖^2),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  nlinarith [sq_nonneg (1 - ‖x‖)]
#print axioms Major.admissible
end WinterGrowth

namespace WinterGrowth
variable {X E V Y : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [Fintype E] [DecidableEq E] {S h : E → X → ℝ} {r z v : E → X} {b : E → ℝ}

theorem extension
    (hs : ∀ a, ContDiff ℝ 1 (S a))
    (hb : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (S a) x‖ ≤ M)
    (ha : ∀ a x, h a x = ⟪v a,x⟫ + b a)
    (m : ℕ) (a : E) : Tame (test S r z h m a) := by
  let L := innerSL ℝ (v a)
  have he : h a = fun x => L x + b a := funext (ha a)
  have hh : Tame (h a) := he.symm ▸ Tame.affine L (b a)
  unfold test WinterTangential.extend
  apply hh.add
  apply Tame.sum
  intro j
  apply Tame.mul (cutoff hs hb m j)
  apply Tame.sub _ hh
  have hp : (fun x => h a (project r z j x)) =
      (fun x => L.comp (tang (r j)) x + (L (z j) + b a)) := by
    funext x
    simp only [he,project, map_add,add_assoc,ContinuousLinearMap.comp_apply]
  rw [hp]
  exact Tame.affine _ _
#print axioms extension

variable [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace Y] {μ : Measure X} {A : Chart V Y μ}

theorem square
    (hs : ∀ a, ContDiff ℝ 1 (S a))
    (hb : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (S a) x‖ ≤ M)
    (ha : ∀ a x, h a x = ⟪v a,x⟫ + b a)
    (H : Admissible A (fun x => 1 + ‖x‖^2))
    (m : ℕ) (a : E) :
    Admissible A (fun x => test S r z h m a x ^ 2) := by
  have t := extension (r:=r) (z:=z) hs hb ha m a
  simpa only [Real.norm_eq_abs,sq_abs] using t.val.admissible t.smooth.continuous H

theorem grad
    (hs : ∀ a, ContDiff ℝ 1 (S a))
    (hb : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (S a) x‖ ≤ M)
    (ha : ∀ a x, h a x = ⟪v a,x⟫ + b a)
    (H : Admissible A (fun x => 1 + ‖x‖^2))
    (m : ℕ) (a : E) :
    Admissible A (energy (test S r z h m a)) := by
  have t := extension (r:=r) (z:=z) hs hb ha m a
  exact t.grad.admissible (t.smooth.continuous_fderiv one_ne_zero) H

#print axioms square
#print axioms grad
end WinterGrowth
end
end

/- Source file Formal/Lean/WinterSoftmax.lean -/
section

/-!
One Gibbs vector on ambient space for all pairs. The identity of measures
is proved on arbitrary measurable sets, before choosing test functions.
-/
open MeasureTheory ProbabilityTheory WinterLayer WinterWedge WinterSlice WinterWinner
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCurtain
set_option maxHeartbeats 850000

variable {V W : Type} [Fintype V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def logit (r : V → W) (b : V → ℝ) (n : ℕ) (x : W) (i : V) :=
  rate n * (⟪r i,x⟫ + b i)

def p (r : V → W) (b : V → ℝ) (n : ℕ) (x : W) (i : V) :=
  Real.exp (logit r b n x i) / ∑ k, Real.exp (logit r b n x k)

variable [Nonempty V]

theorem partition_pos (r : V → W) (b : V → ℝ) (n : ℕ) (x : W) :
    0 < ∑ k, Real.exp (logit r b n x k) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem p_pos (r : V → W) (b : V → ℝ) (n : ℕ) (x : W) (i : V) :
    0 < p r b n x i := div_pos (Real.exp_pos _) (partition_pos r b n x)

theorem sum_p (r : V → W) (b : V → ℝ) (n : ℕ) (x : W) :
    ∑ i, p r b n x i = 1 := by
  unfold p
  rw [← Finset.sum_div, div_self (partition_pos r b n x).ne']

theorem p_smooth (r : V → W) (b : V → ℝ) (n : ℕ) (i : V) :
    ContDiff ℝ ⊤ (fun x => p r b n x i) := by
  unfold p
  apply ContDiff.div
  · unfold logit
    exact (contDiff_const.mul ((innerSL ℝ (r i)).contDiff.add contDiff_const)).exp
  · apply ContDiff.sum
    intro k _
    unfold logit
    exact (contDiff_const.mul ((innerSL ℝ (r k)).contDiff.add contDiff_const)).exp
  exact fun x => (partition_pos r b n x).ne'
#print axioms p_pos
#print axioms sum_p
#print axioms p_smooth

omit [Nonempty V] in
lemma relative (r : V → W) (b : V → ℝ) (n : ℕ) (x : W) (i j : V) :
    p r b n x j = Real.exp (logit r b n x j - logit r b n x i) /
      ∑ k, Real.exp (logit r b n x k - logit r b n x i) := by
  simp_rw [Real.exp_sub]
  rw [← Finset.sum_div, div_div_div_cancel_right₀ (Real.exp_pos _).ne']
  rfl

variable [DecidableEq V] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : V → W} {b : V → ℝ} {a : W} {i j : V}

theorem localized (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j)
    (n : ℕ) (u : W × ℝ) :
    pair (law g hp ij) ‖r j-r i‖ ((b i-b j)/‖r j-r i‖) n u.1 u.2 =
      p r b n (splice (orth (r j-r i)) u) i *
        p r b n (splice (orth (r j-r i)) u) j := by
  let d := r j-r i
  let l := ‖d‖
  let c := (b i-b j)/l
  let x := splice (orth d) u
  let L := law g hp ij
  let z := logit r b n x
  have ne : d ≠ 0 := fun h => axis_ne g ij (by change ⟪d,a⟫ = 0; rw [h,inner_zero_left])
  have main : z j - z i = rate n * l * (u.2-c) := by
    have e : ⟪r j,x⟫ - ⟪r i,x⟫ = u.2 * l := by
      rw [← inner_sub_left]
      change ⟪d,splice (orth d) u⟫ = _
      rw [splice,inner_add_right,orth_drop ne,zero_add,real_inner_smul_right,orth_length ne]
    have lc : l*c = b i-b j := mul_div_cancel₀ _ (norm_ne_zero_iff.mpr ne)
    change rate n * (⟪r j,x⟫ + b j) - rate n * (⟪r i,x⟫ + b i) = _
    linear_combination rate n * e + rate n * lc
  have other (k : V) : z k-z i = rate n*(L.a k u.1 + L.b k u.1 * (u.2-c)) := by
    change rate n * (⟪r k,x⟫ + b k) - rate n * (⟪r i,x⟫ + b i) =
      rate n * (delta r b i j k u.1 + ⟪r k-r i,orth d⟫ * (u.2-c))
    simp only [x,delta,foot,splice,inner_add_right,inner_sub_left,real_inner_smul_right,c,l,d]
    ring
  have den : (∑ k, Real.exp (z k-z i)) = 1 + Real.exp (rate n*l*(u.2-c)) +
      ∑ k ∈ L.K, Real.exp (rate n*(L.a k u.1 + L.b k u.1 * (u.2-c))) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ij.symm, Finset.mem_univ j⟩),
      sub_self, Real.exp_zero, main, ← add_assoc]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => congrArg Real.exp (other k))
  change pair L l c n u.1 u.2 = p r b n x i * p r b n x j
  rw [relative r b n x i i,relative r b n x i j,den,sub_self,Real.exp_zero,main,
    div_mul_div_comm,one_mul,← pow_two]
  rfl
#print axioms localized

theorem regularized_eq (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j) (n : ℕ) :
    WinterNormal.regularized (law g hp ij) (orth (r j-r i)) ‖r j-r i‖
      ((b i-b j)/‖r j-r i‖) n = (stdGaussian W).withDensity
      (fun x => ENNReal.ofReal (rate n * (p r b n x i * p r b n x j))) := by
  have ne : r j-r i ≠ 0 := fun h => axis_ne g ij (by rw [h,inner_zero_left])
  have m (k : V) : Measurable (fun x => p r b n x k) :=
    (p_smooth r b n k).continuous.measurable
  have mn : Measurable (fun x => ENNReal.ofReal (rate n * (p r b n x i * p r b n x j))) :=
    (measurable_const.mul ((m i).mul (m j))).ennreal_ofReal
  ext s hs
  rw [WinterNormal.regularized,Measure.map_apply (splice_meas _) hs,
    WinterNormal.layers,withDensity_apply _ ((splice_meas _) hs),
    withDensity_apply _ hs, ← splice_law (orth_unit ne),
    setLIntegral_map hs mn (splice_meas _)]
  simp only [WinterNormal.weight,localized g hp ij]
  rfl
#print axioms regularized_eq
end WinterCurtain
end
end

/- Source file Formal/Lean/WinterBulk.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterSlice Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
open WinterCurtain WinterVariation WinterStar WinterBounds WinterPair
open WinterCells WinterWedge
set_option maxHeartbeats 1300000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {r : V → W} {b : V → ℝ} {a : W} {i j : V}

def ν (r : V → W) (b : V → ℝ) (i j : V) (n : ℕ) :=
  (stdGaussian W).withDensity
      (fun x => ENNReal.ofReal (WinterWedge.rate n * (p r b n x i * p r b n x j)))

theorem pair_chart (g : Good r a) (hp : ∀ k, mass r b k ≠ 0) (ij : i ≠ j) {μ : Measure W}
    (m : μ = layer a (frame a r b) i j) :
    ∃ C : WinterInterface.Chart V W μ, C.ν = ν r b i j ∧
      WinterInterface.Admissible C (fun x => 1+‖x‖^2) := by
  subst μ
  have hn := nonzero g ij
  have hunit := orth_unit (norm_pos_iff.mp hn)
  have fin := finite_layer a (frame a r b) i j
  refine ⟨WinterNormal.chart (law g hp ij) _ hn hunit rfl
    (law_ma g hp ij) (law_mb g hp ij) fin (tested g hp ij),?_,
    WinterNormal.admissible _ _ _ _ _ _ _ _ _⟩
  exact funext (regularized_eq g hp ij)

variable {E : Type} [Fintype E] {e f : E → V}

/-- One purely volumetric assertion. The functions are differences of
vertex potentials. There is no inequality here for arbitrary edge data. -/
def Bulk (r : V → W) (b : V → ℝ) : Prop :=
  ∀ (k : ℕ) (e f : Fin k → V), Edges e f →
    ∀ (n : ℕ) (F : Fin k → W → ℝ), (∃ U : V → W → ℝ, (∀ i, ContDiff ℝ 1 (U i)) ∧
      ∀ u x, F u x = U (e u) x - U (f u) x) →
    (∀ u, Integrable (fun x => F u x ^ 2) (ν r b (e u) (f u) n)) →
    (∀ u, Integrable (WinterInterface.energy (F u)) (ν r b (e u) (f u) n)) →
    ∃ c : V → ℝ, (∑ u, ∫ x, (F u x + edge e f c u)^2 ∂ν r b (e u) (f u) n) ≤
      ∑ u, ∫ x, WinterInterface.energy (F u) x ∂ν r b (e u) (f u) n

def Estimate (V W : Type) [Fintype V] [Nonempty V] [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] :=
    ∀ (r : V → W) (b : V → ℝ), Function.Injective r → (∀ k, mass r b k ≠ 0) → Bulk r b

#print axioms pair_chart
#print axioms Bulk
end WinterBridge
end
end

/- Source file Formal/Lean/WinterFiniteCut.lean -/
section

/-!
A one-cut range argument. Approximation takes place on the input side
of the drift applied to the inverse Laplacian. Only a single sufficiently
high cutoff is needed. No drift derivatives or Galerkin stability are used.
-/
open MeasureTheory Submodule Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVolume
section
variable {H F : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A finite rank perturbation of the identity is onto if it is injective.
This elementary argument does not use a spectral theorem. -/
theorem onto_finite (A : H →L[ℝ] F) (B : F →L[ℝ] H)
    (inj : ∀ x, x + B (A x) = 0 → x = 0) :
    ∀ y, ∃ x, x + B (A x) = y := by
  let R : F →ₗ[ℝ] F := LinearMap.id + A.toLinearMap.comp B.toLinearMap
  have one : Function.Injective R := by
    refine LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr ?_)
    intro x h
    change x + A (B x) = 0 at h
    have e : B x = 0 := inj _ (by rw [← map_add, h, map_zero])
    simpa [e] using h
  intro y
  obtain ⟨z,hz⟩ := LinearMap.injective_iff_surjective.mp one (A y)
  change z + A (B z) = A y at hz
  refine ⟨y - B z, ?_⟩
  rw [map_sub, ← hz, add_sub_cancel_right, sub_add_cancel]
#print axioms onto_finite

variable {D : Type}

/-- If L has dense range, and S controls L, a single approximant
of the form I + BA for S L⁻¹ suffices to rule out the cokernel of S. -/
theorem one_cut (A : H →L[ℝ] F) (B : F →L[ℝ] H)
    (L S : D → H) (dense : DenseRange L)
    {C δ : ℝ} (pos : 0 ≤ C) (small : 3 * δ * C ≤ 1)
    (bound : ∀ u, ‖L u‖ ≤ C * ‖S u‖)
    (approx : ∀ u, ‖S u - (L u + B (A (L u)))‖ ≤ δ * ‖L u‖)
    (z : H) (orth : ∀ u, ⟪z,S u⟫ = 0) : z = 0 := by
  let R := fun x => x + B (A x)
  have hc : Continuous R := continuous_id.add (B.continuous.comp A.continuous)
  have gap (u : D) : 2 * ‖S u - R (L u)‖ ≤ ‖R (L u)‖ := by
    have a : 3 * ‖S u - R (L u)‖ ≤ ‖S u‖ := by
      by_cases dp : δ ≤ 0
      · have ll : ‖S u - R (L u)‖ ≤ 0 :=
          (approx u).trans (mul_nonpos_of_nonpos_of_nonneg dp (norm_nonneg _))
        linarith [norm_nonneg (S u)]
      have le : ‖S u - R (L u)‖ ≤ δ * ‖L u‖ := approx u
      nlinarith only [le, mul_le_mul_of_nonneg_left (bound u) (le_of_not_ge dp),
        mul_le_mul_of_nonneg_right small (norm_nonneg (S u))]
    linarith only [a,norm_le_norm_sub_add (S u) (R (L u))]
  have inj (x : H) (h : x + B (A x) = 0) : x = 0 := by
    have aux : ‖x‖ ≤ C * (2 * ‖R x‖) := by
      refine dense.induction_on (p := fun v => ‖v‖ ≤ C * (2 * ‖R v‖)) x
        (isClosed_le continuous_norm ((hc.norm.const_mul 2).const_mul C)) ?_
      intro u
      refine (bound u).trans (mul_le_mul_of_nonneg_left ?_ pos)
      linarith only [gap u, norm_nonneg (R (L u)), norm_le_norm_sub_add (S u) (R (L u))]
    change R x = 0 at h
    simpa [h] using aux
  obtain ⟨x,hx⟩ := onto_finite A B inj z
  change R x = z at hx
  have h : 2 * ⟪z,R x⟫ ≤ ‖z‖ * ‖R x‖ := by
    refine dense.induction_on (p := fun v => 2 * ⟪z,R v⟫ ≤ ‖z‖ * ‖R v‖) x
      (isClosed_le ((continuous_const.inner hc).const_mul 2) (hc.norm.const_mul ‖z‖)) ?_
    intro u
    have hh := norm_inner_le_norm (𝕜 := ℝ) z (R (L u) - S u)
    rw [inner_sub_right,orth,sub_zero,Real.norm_eq_abs,norm_sub_rev] at hh
    nlinarith only [hh, le_abs_self ⟪z,R (L u)⟫,
      mul_le_mul_of_nonneg_left (gap u) (norm_nonneg z)]
  rw [hx,real_inner_self_eq_norm_sq] at h
  exact norm_eq_zero.mp (by nlinarith)
#print axioms one_cut
end
end WinterVolume
end
end

/- Source file Formal/Lean/WinterDriftCut.lean -/
section
open MeasureTheory Submodule Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace WinterVolume
variable {C D H G : Type} [AddCommGroup C] [Module ℝ C]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- For Neumann data on a fixed cube, L is minus the ordinary
Laplacian plus the ordinary constant mode. P reads finitely many
ordinary coefficients. E reconstructs the gradient of the corresponding
inverse Laplacian. B maps gradients to the first-order term. -/
structure DriftCut (T : D → H) (K : C →ₗ[ℝ] H) (grad : D → G) where
  [fdK : FiniteDimensional ℝ K.range]
  L : D → H
  mean : D → C
  B : G →L[ℝ] H
  F : Type
  [add : NormedAddCommGroup F]
  [space : NormedSpace ℝ F]
  [fd : FiniteDimensional ℝ F]
  P : H →L[ℝ] F
  E : F →L[ℝ] G
  dense : DenseRange L
  constants : ∀ c u, ⟪K c,T u⟫ = 0
  split : ∀ u, T u + K (mean u) = L u + B (grad u)
  ε : ℝ
  small : 3 * (‖B‖ * ε) * (1 + ‖B‖) ≤ 1
  low : ∀ u, ‖grad u - E (P (L u))‖ ≤ ε * ‖L u‖

attribute [local instance] DriftCut.add DriftCut.space DriftCut.fd

variable {T : D → H} {K : C →ₗ[ℝ] H} {grad : D → G}

/-- A priori control in the actual weighted norm. -/
theorem DriftCut.control (d : DriftCut T K grad)
    (coercive : ∀ u, ‖grad u‖^2 ≤ ‖T u‖^2) (u : D) :
    ‖d.L u‖ ≤ (1 + ‖d.B‖) * ‖T u + K (d.mean u)‖ := by
  let S := T u + K (d.mean u)
  have gs : ‖grad u‖ ≤ ‖S‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((coercive u).trans ?_)
    unfold S
    rw [norm_add_sq_real,real_inner_comm,d.constants]
    nlinarith
  have bs := (d.B.le_opNorm (grad u)).trans
    (mul_le_mul_of_nonneg_left gs (norm_nonneg _))
  have eq : S - d.B (grad u) = d.L u := by unfold S; rw [d.split,add_sub_cancel_right]
  change ‖d.L u‖ ≤ (1 + ‖d.B‖) * ‖S‖
  rw [← eq]
  linarith only [norm_sub_le S (d.B (grad u)),bs]
#print axioms DriftCut.control

/-- Only gradient coercivity is used. Control of second derivatives,
a Galerkin stability result, differentiability of the drift and a
spectral theorem for the weighted operator are all unnecessary. -/
theorem DriftCut.kernel (d : DriftCut T K grad)
    (coercive : ∀ u, ‖grad u‖^2 ≤ ‖T u‖^2)
    (z : H) (hz : ∀ u, ⟪z,T u⟫ = 0) : ∃ c, K c = z := by
  let : FiniteDimensional ℝ K.range := d.fdK
  obtain ⟨c,hc⟩ := LinearMap.mem_range.mp (K.range.starProjection_apply_mem z)
  have hp : z - K c ∈ K.rangeᗮ := by
    rw [hc]
    exact sub_starProjection_mem_orthogonal z
  refine ⟨c, (sub_eq_zero.mp ?_).symm⟩
  apply one_cut d.P (d.B.comp d.E) d.L (fun u => T u + K (d.mean u)) d.dense
    (by positivity) d.small (d.control coercive)
  · intro u
    rw [d.split,ContinuousLinearMap.comp_apply,add_sub_add_left_eq_sub,← map_sub]
    refine (d.B.le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (d.low u) (norm_nonneg _)
  · intro u
    rw [inner_add_right,(K.range.mem_orthogonal' _).mp hp _
      (LinearMap.mem_range_self K _),inner_sub_left,hz,d.constants,sub_self,zero_add]
#print axioms DriftCut.kernel

variable [AddCommGroup D] [Module ℝ D] [CompleteSpace H]
theorem drift_duality (T : D →ₗ[ℝ] H) (K : C →ₗ[ℝ] H) (grad : D → G)
    (f : H) (g : G) (d : DriftCut T K grad)
    (green : ∀ u, ⟪f,T u⟫ = ⟪g,grad u⟫)
    (coercive : ∀ u, ‖grad u‖^2 ≤ ‖T u‖^2) :
    ∃ c, ‖f + K c‖^2 ≤ ‖g‖^2 :=
  duality T K grad f g (d.kernel coercive) green coercive
#print axioms drift_duality
end WinterVolume
end
end

/- Source file Formal/Lean/WinterCubeCut.lean -/
section
/-!
Construct the interface and perturbation certificates directly
from one finite input cut per cube. The projected Bochner and Green
identities of the original cube formulation are unchanged.
-/
noncomputable section
open MeasureTheory Submodule Filter Topology WinterInterface
open scoped RealInnerProductSpace
namespace WinterVolume
variable {J Ω : Type} [Fintype J] [MeasurableSpace Ω]
structure CutCore (J Ω C : Type) [AddCommGroup C] [Module ℝ C] [Fintype J] [MeasurableSpace Ω]
    (cost : C → ℝ) (energy : ℝ) where
  D : Type
  H : Type
  G : Type
  [addD : AddCommGroup D]
  [modD : Module ℝ D]
  [addH : NormedAddCommGroup H]
  [innerH : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  [addG : NormedAddCommGroup G]
  [innerG : InnerProductSpace ℝ G]
  T : D →ₗ[ℝ] H
  K : C →ₗ[ℝ] H
  grad : D → G
  f : H
  g : G
  scalar : ∀ u, Scalar J Ω (‖grad u‖^2) (‖T u‖^2)
  green : ∀ u, ⟪f,T u⟫ = ⟪g,grad u⟫
  cut : DriftCut T K grad
  target : ∀ c, cost c = ‖f + K c‖^2
  gradient : energy = ‖g‖^2

attribute [local instance] CutCore.addD CutCore.modD CutCore.addH CutCore.innerH CutCore.complete
  CutCore.addG CutCore.innerG

variable {C : Type} [AddCommGroup C] [Module ℝ C]
theorem cut_cube {q : C → ℝ} {a : ℝ} (B : CutCore J Ω C q a) :
    ∃ c, q c ≤ a := by
  have hc (u : B.D) : ‖B.grad u‖^2 ≤ ‖B.T u‖^2 :=
    (le_add_of_nonneg_right (B.scalar u).nonneg).trans (gain (B.scalar u))
  obtain ⟨c,h⟩ := drift_duality B.T B.K B.grad B.f B.g B.cut B.green hc
  exact ⟨c,(le_of_eq (B.target c)).trans (h.trans (le_of_eq B.gradient.symm))⟩
#print axioms cut_cube

variable {X E : Type} [MeasurableSpace X] [Fintype E]
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [BorelSpace X]
    [DecidableEq E] {V Y : Type} [MeasurableSpace Y]
    {μ : E → Measure X} {r : E → X} {h : E → X → ℝ}
open WinterTangential

set_option maxHeartbeats 1500000 in
/-- The domain index t is exhausted before the layer limit n
and the tangential limit m. This constructs the volume field. -/
def assemble_cut (d : C →ₗ[ℝ] E → ℝ)
    (A : ∀ a, Chart V Y (μ a))
    (S : E → X → ℝ) (z : E → X) (R : Exhaust X)
    (smooth : ∀ a, ContDiff ℝ 1 (S a))
    (smooth_h : ∀ a, ContDiff ℝ 1 (h a))
    (good : ∀ a, ∀ᵐ x ∂μ a, wins S a x ∧ project r z a x = x)
    (square : ∀ m a, Admissible (A a) (fun x => test S r z h m a x ^ 2))
    (grad : ∀ m a, Admissible (A a) (energy (test S r z h m a)))
    (cubes : ∀ m n t : ℕ, CutCore J Ω C
      (fun c => ∑ a, ∫ x in R.s t, (test S r z h m a x + d c a)^2 ∂(A a).ν n)
      (∑ a, ∫ x in R.s t, energy (test S r z h m a) x ∂(A a).ν n)) :
    Input V Y d μ r h := by
  have lin (m : ℕ) (a : E) : Admissible (A a) (test S r z h m a) :=
    WinterCenter.linear_admissible (A a)
      (extend_C1 S _ smooth (proj_smooth r z) m (smooth_h a)).continuous
      (square m a)
  refine ⟨A,S,z,smooth,good,fun a => WinterCenter.mass_admissible (A a),lin,square,grad,?_⟩
  intro m n
  exact exhaustion R d (fun a => (A a).ν n) (test S r z h m)
    (fun a => energy (test S r z h m a))
    (fun a => (A a).finite n) (fun a => (lin m a).1 n)
    (fun a => (square m a).1 n) (fun a => (grad m a).1 n)
    (fun t => cut_cube (cubes m n t))
#print axioms assemble_cut
end WinterVolume
open MeasureTheory Filter Topology WinterInterface WinterTangential WinterBounds
  WinterPolar WinterVolume
open scoped RealInnerProductSpace
namespace WinterStar
variable {X J Y E : Type} [MeasurableSpace X] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [BorelSpace X] [MeasurableSpace Y]
    {μ : Measure X}

variable [Fintype E] [DecidableEq E] {ν : E → Measure X}
    {r : E → X} {h k : E → X → ℝ} {C : Type} {d : C → E → ℝ}

variable [AddCommGroup C] [Module ℝ C] {D : C →ₗ[ℝ] E → ℝ}
    {U Ω : Type} [Fintype U] [MeasurableSpace Ω]

set_option maxHeartbeats 850000 in
/-- Supply core estimates for the perturbed fields. No extra chart,
envelope or regularity hypotheses on their extensions are required. -/
theorem volume_of_cut (I : Input J Y D ν r h)
    (hs : ∀ a, ∃ M, ∀ x, ‖fderiv ℝ (I.S a) x‖ ≤ M)
    (hh : ∀ a, ContDiff ℝ 1 (h a)) (hk : ∀ a, Bounded (k a))
    (R : Exhaust X)
    (cubes : ∀ (t : ℝ) (m n l : ℕ), CutCore U Ω C
      (fun c => ∑ a, ∫ x in R.s l,
        (test I.S r I.z (fun a => perturb (h a) (k a) t) m a x + D c a)^2 ∂(I.A a).ν n)
      (∑ a, ∫ x in R.s l, energy
        (test I.S r I.z (fun a => perturb (h a) (k a) t) m a) x ∂(I.A a).ν n)) :
    Volume I k := by
  intro t m n
  let F := test I.S r I.z (fun a => perturb (h a) (k a) t) m
  have ad (a : E) :
      Admissible (I.A a) (fun x => F a x^2) ∧ Admissible (I.A a) (energy (F a)) := by
    unfold F test
    rw [extend_perturb]
    exact perturb_admissible (test_c1 I hh m a)
      (extension I.smooth hs r I.z m (hk a)) t (I.square m a) (I.grad m a)
  have hc (a : E) : ContDiff ℝ 1 (F a) :=
    extend_C1 I.S _ I.smooth (proj_smooth r I.z) m (perturb_c1 (hh a) (hk a).smooth t)
  exact exhaustion R D (fun a => (I.A a).ν n) F (fun a => energy (F a))
    (fun a => (I.A a).finite n)
    (fun a => (WinterCenter.linear_admissible (I.A a) (hc a).continuous (ad a).1).1 n)
    (fun a => (ad a).1.1 n) (fun a => (ad a).2.1 n)
    (fun l => cut_cube (cubes t m n l))
#print axioms WinterStar.volume_of_cut
end WinterStar
end
end

/- Source file Formal/Lean/WinterTrueCubes.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterStar WinterVolume WinterCurtain WinterWedge

def box (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (t : ℕ) := {x : W | ∀ k, |⟪stdOrthonormalBasis ℝ W k,x⟫| ≤ (t:ℝ)+1}

def cubeExhaust (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] : Exhaust W where
  s := box W
  meas t := by
    unfold box
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (by fun_prop) measurable_const
  mono := by
    intro m n h x hx k
    exact (hx k).trans (add_le_add_left (Nat.cast_le.mpr h) _)
  covers := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨t,ht⟩ := exists_nat_gt ‖x‖
    apply mem_iUnion.mpr
    refine ⟨t,fun k => ?_⟩
    have H := abs_real_inner_le_norm (stdOrthonormalBasis ℝ W k) x
    rw [(stdOrthonormalBasis ℝ W).orthonormal.1 k,one_mul] at H
    exact H.trans (by linarith)

omit [DecidableEq V] in
theorem finite_weight (r : V → W) (b : V → ℝ) (i j : V) (n : ℕ) :
    IsFiniteMeasure (ν r b i j n) := by
  have hp (x : W) (k : V) : p r b n x k ≤ 1 :=
    (Finset.single_le_sum (f:=p r b n x) (fun l _ =>
      (p_pos r b n x l).le) (Finset.mem_univ k)).trans_eq (sum_p r b n x)
  have hc (k : V) := (p_smooth r b n k).continuous
  have hi : Integrable (fun x => rate n * (p r b n x i * p r b n x j)) (stdGaussian W) := by
    refine (integrable_const (rate n)).mono'
      (continuous_const.mul ((hc i).mul (hc j))).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have hr := WinterLayer.hrate n
    have hi := p_pos r b n x i
    have hj := p_pos r b n x j
    rw [Real.norm_eq_abs,abs_of_pos (mul_pos hr (mul_pos hi hj))]
    exact mul_le_of_le_one_right hr.le
      ((mul_le_of_le_one_right hi.le (hp x j)).trans (hp x i))
  exact isFiniteMeasure_withDensity hi.lintegral_lt_top.ne

def edgeLinear {E : Type} (e f : E → V) : (V → ℝ) →ₗ[ℝ] E → ℝ where
  toFun := edge e f
  map_add' c d := by ext; simp [edge]; ring
  map_smul' t c := by ext; simp [edge,mul_sub]

#print axioms cubeExhaust
#print axioms finite_weight

end WinterBridge
end
end

/- Source file Formal/Lean/WinterCubeDensity.lean -/
section
open Set Filter Topology MeasureTheory ProbabilityTheory WinterBridge WinterCurtain WinterWedge
open scoped RealInnerProductSpace ENNReal
noncomputable section
namespace WinterHilbert
set_option maxHeartbeats 1150000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

omit [MeasurableSpace W] [BorelSpace W] in
theorem box_compact (t : ℕ) : IsCompact (box W t) := by
  let R := (t:ℝ)+1
  let B := stdOrthonormalBasis ℝ W
  let C := B.repr.toHomeomorph.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ W) => ℝ)).toHomeomorph
  have eq : box W t = C ⁻¹' Icc (fun _ => -R) (fun _ => R) := by
    ext x
    change (∀ i, |⟪B i,x⟫| ≤ R) ↔ (∀ i, -R ≤ B.repr x i) ∧ (∀ i, B.repr x i ≤ R)
    simp only [abs_le,B.repr_apply_apply,forall_and]
  rw [eq,C.isCompact_preimage]
  exact isCompact_Icc

def flat (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] (t : ℕ) :=
  (volume : Measure W).restrict (box W t)

instance flat_finite (t : ℕ) : IsFiniteMeasure (flat W t) :=
  ⟨by rw [flat,Measure.restrict_apply MeasurableSet.univ,univ_inter]
      exact (box_compact t).measure_lt_top⟩

def gauss (x : W) := (Real.sqrt (2*Real.pi))⁻¹ ^ Module.finrank ℝ W * Real.exp (-(‖x‖^2)/2)

/-- The density of the standard Gaussian as an equality of measures on W. -/
theorem gaussian_law (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] :
    stdGaussian W = volume.withDensity (fun x => ENNReal.ofReal (gauss x)) := by
  let d := Module.finrank ℝ W
  let e := (stdOrthonormalBasis ℝ W).repr.symm
  let T (u : Fin d → ℝ) := e (WithLp.toLp 2 u)
  have pres : MeasurePreserving T volume volume :=
    e.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin d))
  have law : stdGaussian W =
      (volume.withDensity (fun u => ENNReal.ofReal (WinterDensity.productPDF u))).map T := by
    rw [←stdGaussian_map e, ←map_pi_eq_stdGaussian, WinterDensity.product_law,
      Measure.map_map e.continuous.measurable (PiLp.volume_preserving_toLp (Fin d)).measurable]
    rfl
  have mg : Measurable (fun x : W => ENNReal.ofReal (gauss x)) := by unfold gauss;fun_prop
  ext s hs
  rw [law,Measure.map_apply pres.measurable hs,withDensity_apply _ (pres.measurable hs),
    withDensity_apply _ hs,←lintegral_indicator (pres.measurable hs),←lintegral_indicator hs,
    ← pres.lintegral_comp (mg.indicator hs)]
  apply lintegral_congr_ae
  filter_upwards with u
  by_cases hu : T u ∈ s
  · rw [indicator_of_mem (show u ∈ T ⁻¹' s from hu),indicator_of_mem hu]
    simp only [gauss,T,e.norm_map,WinterDensity.productPDF_eval,d]
  · rw [indicator_of_notMem (show u ∉ T ⁻¹' s from hu),indicator_of_notMem hu]

def density (r : V → W) (b : V → ℝ) (i j : V) (n : ℕ) (x : W) :=
  gauss x * (rate n * (p r b n x i * p r b n x j))

omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem density_pos (r : V → W) (b : V → ℝ) (i j : V) (n : ℕ) (x : W) :
    0 < density r b i j n x :=
  mul_pos (by unfold gauss; positivity)
    (mul_pos (WinterLayer.hrate n) (mul_pos (p_pos _ _ _ _ _) (p_pos _ _ _ _ _)))

omit [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] in
theorem density_cont (r : V → W) (b : V → ℝ) (i j : V) (n : ℕ) :
    Continuous (density r b i j n) :=
  (show Continuous (gauss : W → ℝ) from by unfold gauss;fun_prop).mul
    (continuous_const.mul ((p_smooth _ _ _ _).continuous.mul (p_smooth _ _ _ _).continuous))

theorem nu_law (r : V → W) (b : V → ℝ) (i j : V) (n : ℕ) :
    ν r b i j n = volume.withDensity (fun x => ENNReal.ofReal (density r b i j n x)) := by
  have mg : Measurable (fun x : W => ENNReal.ofReal (gauss x)) := by unfold gauss;fun_prop
  have mp : Measurable (fun x => ENNReal.ofReal (rate n * (p r b n x i * p r b n x j))) :=
    (continuous_const.mul ((p_smooth _ _ _ _).continuous.mul
      (p_smooth _ _ _ _).continuous)).measurable.ennreal_ofReal
  rw [ν,gaussian_law,←withDensity_mul volume mg mp]
  congr 1
  funext x
  exact (ENNReal.ofReal_mul (show 0 ≤ gauss x from by unfold gauss; positivity)).symm

#print axioms box_compact
#print axioms gaussian_law
#print axioms nu_law
end WinterHilbert
end
end
