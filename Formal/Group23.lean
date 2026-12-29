module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group21
public import Formal.Group22
public import Formal.Group17
public import Formal.Group20
public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Calculus.FDeriv.Extend

@[expose] public section

/- Source file Formal/Lean/WinterReduction.lean -/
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
open WinterTangential WinterInterface WinterPolar
variable {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ} {s : ℝ}
    {k : ℕ} {l : Path α r b}
open WinterEndpoint WithLp

theorem interior [Nontrivial W] (l : Path α r b) (hs : s ∈ I)
    (est : Bulk (r s) (b s)) : ∃ c : WinterVariation.Chart l s W, Analytic c hs := by
  obtain ⟨k,q,a,g,L,meas,_⟩ := WinterShift.actual_sheet l hs
  have hp (i : V) : mass (r s) (b s) i ≠ 0 := by
    rw [masses (l.distinct s hs) (l.best s hs)]
    exact (l.pos i).ne'
  have data := fun u => pair_chart g hp (L.distinct u) (meas u)
  exact applied hs q L (fun u =>
    (meas u).trans (layer_eq_surfaces l hs g (L.distinct u)))
    (fun u => (data u).choose) (fun u => (data u).choose_spec.1)
    (fun u => (data u).choose_spec.2) est

theorem along [Nontrivial W] (est : Estimate V W) (α : V → ℝ) (P Q : V → W) :
    RegularAlong W α P Q := by
  intro b l _ s hs
  apply interior l hs
  apply est _ _ (l.distinct s hs)
  intro k
  rw [masses (l.distinct s hs) (l.best s hs)]
  exact (l.pos k).ne'

/-- The only analytic input is now a weighted volume estimate for
differences of continuously differentiable vertex potentials. -/
theorem strict (est : Estimate V W) {P Q : V → W}
    (u : Blocks P Q) (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (inj : ∀ i j, P i = P j → Q i = Q j → i = j)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖Q i-Q j‖^2)) :
    StrictConcaveOn ℝ (Icc 0 1) (fun s => value α (lift P Q s)) := by
  have : Nontrivial W := by
    by_contra! h
    exact ne (by rw [Subsingleton.elim P Q])
  exact strict_analytic u ha hs inj ne (along est α P Q)

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F] {P : V → E} {Q : V → F}

theorem hull (est : Estimate V (WithLp 2 (E × F)))
    (v : Vertices P) (w : Vertices Q) (hm : mass P 0 = mass Q 0)
    (pq : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖)
    (qp : ∀ i j, IsEdge Q i j → ‖P i-P j‖ ≤ ‖Q i-Q j‖) :
    ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i := by
  rcases subsingleton_or_nontrivial V with H|H
  · apply hull_isometry
    intro i j
    rw [H.elim i j,sub_self,sub_self,norm_zero,norm_zero]
  obtain ⟨i,j,hij⟩ := exists_pair_ne V
  have : Nontrivial (WithLp 2 (E × F)) :=
    ⟨left F P i,left F P j,(v.left F).inj.ne hij⟩
  exact rigidity v w hm pq qp (along est _ _ _) (along est _ _ _)

#print axioms interior
#print axioms along
#print axioms strict
#print axioms hull
end WinterBridge
end
end

/- Source file Formal/Lean/WinterConeWidth.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterCells WinterVariation WinterWinner WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1300000

variable {V E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : V → E} {Q : V → F}

def normalCone (C : Set E) (p : E) := {x | ∀ q ∈ C, ⟪q-p,x⟫ ≤ 0}

theorem normal_iff (i : V) (x : E) :
    x ∈ normalCone (poly P) (P i) ↔ ∀ j, ⟪P j,x⟫ ≤ ⟪P i,x⟫ := by
  constructor
  · intro h j
    have H := h _ (mem_poly P j)
    rwa [inner_sub_left,sub_nonpos] at H
  intro h y hy
  rw [inner_sub_left,sub_nonpos]
  have sub : poly P ⊆ {z | ⟪z,x⟫ ≤ ⟪P i,x⟫} := by
    refine convexHull_min ?_ ?_
    · rintro _ ⟨j,rfl⟩
      exact h j
    intro z hz w hw a b ha hb hab
    change ⟪z,x⟫ ≤ ⟪P i,x⟫ at hz
    change ⟪w,x⟫ ≤ ⟪P i,x⟫ at hw
    simp only [mem_ofPred_eq,inner_add_left,real_inner_smul_left]
    exact (add_le_add (mul_le_mul_of_nonneg_left hz ha)
      (mul_le_mul_of_nonneg_left hw hb)).trans (by rw [←add_mul,hab,one_mul])
  exact sub hy

variable [Fintype V] [Nonempty V]

theorem normal_domain (P : V → E) (i : V) :
    normalCone (poly P) (P i) = domain P 0 i := by
  ext x
  rw [normal_iff]
  change _ ↔ ⟪P i,x⟫ + (0:V → ℝ) i = WinterWinner.top P 0 x
  simp only [WinterWinner.top, Pi.zero_apply,add_zero]
  constructor
  · exact fun h => le_antisymm (Finset.le_sup' (fun k => ⟪P k,x⟫) (Finset.mem_univ i))
      (Finset.sup'_le _ _ (fun j _ => h j))
  intro e j
  rw [e]
  exact Finset.le_sup' (fun k => ⟪P k,x⟫) (Finset.mem_univ j)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

def angle (P : V → E) (i : V) := (stdGaussian E).real (normalCone (poly P) (P i))

omit [BorelSpace E] in
theorem angle_eq (P : V → E) : angle P = mass P 0 := by
  funext i
  rw [angle, normal_domain, mass]

def width (P : V → E) :=
  ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i => ⟪P i,x⟫) ∂stdGaussian E

theorem width_eq (v : Vertices P) : width P = value (angle P) P := by
  have eq := against (separated v.inj 0) 0 (angle_eq P).symm
  rw [winner (separated v.inj 0) (angle_eq P).symm, eq.2 rfl]
  simp [width,cost,WinterWinner.top]

theorem value_left (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (α : V → ℝ) (P : V → E) : value α (left F P) = value α P := by
  unfold value
  refine iInf_congr fun b => ?_
  unfold cost
  let G (z : E × F) := WinterWinner.top P b z.1
  have he : WinterWinner.top (left F P) b = fun x => G x.ofLp := by
    funext x
    simp [WinterWinner.top,left,G,prod_inner_apply]
  have mg : Measurable G := (cont P b).measurable.comp measurable_fst
  have hof : Measurable (fun x : WithLp 2 (E × F) => ofLp x) :=
    (MeasurableEquiv.toLp 2 (E × F)).symm.measurable
  rw [he, ←integral_map hof.aemeasurable mg.aestronglyMeasurable, stdGaussian_pair,
    integral_prod _ ((WinterWinner.integrable P b).comp_fst _)]
  simp

theorem value_right (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (α : V → ℝ) (Q : V → F) : value α (right E Q) = value α Q := by
  unfold value
  refine iInf_congr fun b => ?_
  unfold cost
  let G (z : E × F) := WinterWinner.top Q b z.2
  have he : WinterWinner.top (right E Q) b = fun x => G x.ofLp := by
    funext x
    simp [WinterWinner.top,right,G,prod_inner_apply]
  have mg : Measurable G := (cont Q b).measurable.comp measurable_snd
  have hof : Measurable (fun x : WithLp 2 (E × F) => ofLp x) :=
    (MeasurableEquiv.toLp 2 (E × F)).symm.measurable
  rw [he, ←integral_map hof.aemeasurable mg.aestronglyMeasurable, stdGaussian_pair,
    integral_prod _ ((WinterWinner.integrable Q b).comp_snd _)]
  simp

#print axioms normal_domain
#print axioms angle_eq
#print axioms width_eq
#print axioms value_left
#print axioms value_right
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterStrictSupport.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterCells WinterVariation WinterWinner
  WinterRadial WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1450000

theorem upper {f : ℝ → ℝ} {a : ℝ} (conc : ConcaveOn ℝ (Icc 0 1) f)
    (d : HasDerivWithinAt f a (Ici 0) 0) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) :
    (f t-f 0)/t ≤ a := by
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp
    (d.mono Ioi_subset_Ici_self)
  apply ge_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsGT ht] with x hx
  have cmp := conc.slope_anti (left_mem_Icc.mpr zero_le_one)
    (show x ∈ Icc (0:ℝ) 1 \ {0} from ⟨⟨hx.1.le,hx.2.le.trans h1⟩,hx.1.ne'⟩)
    (show t ∈ Icc (0:ℝ) 1 \ {0} from ⟨⟨ht.le,h1⟩,ht.ne'⟩) hx.2.le
  simpa only [slope_def_field,sub_zero] using cmp

theorem upper_strict {f : ℝ → ℝ} {a : ℝ} (conc : StrictConcaveOn ℝ (Icc 0 1) f)
    (d : HasDerivWithinAt f a (Ici 0) 0) : f 1 < f 0+a := by
  have b := upper conc.concaveOn d (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  have e := conc.slope_anti_adjacent (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  norm_num at b e
  linarith

variable {V W Y : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace W]
    [BorelSpace W] [FiniteDimensional ℝ W] {P Q : V → W}
    {α : V → ℝ} {μ : V → V → Measure W} [MeasurableSpace Y]

theorem initial_derivative (u : Blocks P Q) (v : Vertices P) (m : mass P 0 = α)
    (reg : RegularAlong Y α P Q) (surf : Area P 0 (gauss (scaleFactor W)) μ) :
    HasDerivWithinAt (obj α (lift P Q)) (formula (lift P Q) μ) (Ici 0) 0 ∧
    ConcaveOn ℝ (Icc 0 1) (obj α (lift P Q)) := by
  obtain ⟨b,p,eq⟩ := path_exists (α:=α) u (by rw [←m];exact v.positive)
    (by rw [←m];exact mass_total v.inj _) (fun _ _ hp _ => v.inj hp)
  have all := reg b p eq
  have ch : ∀ s ∈ I, Nonempty (Chart p s Y) := fun s hs => ⟨(all s hs).choose⟩
  have e : lift P Q 0 = P := by funext i;simp [lift]
  have init : Tendsto (WinterVariation.slope p) (𝓝[>] 0) (𝓝 (formula (lift P Q) μ)) := by
    apply slope_limit (μ:=μ) _ all (anchor v m p)
    · rwa [e]
    · rw [e];exact v
  have co : ContinuousOn (obj α (lift P Q)) (Icc 0 1) :=
    (value_cont p.pos p.unit).comp_continuousOn p.cont
  have inside : I ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT zero_lt_one
  refine ⟨hasDerivWithinAt_Ici_of_tendsto_deriv ?_
    ((co 0 (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
    inside ?_,WinterVariation.weak ch⟩
  · intro s hs
    exact (first (ch s hs).some.z hs).differentiableAt.differentiableWithinAt
  · apply init.congr'
    filter_upwards [inside] with s hs
    exact (real_deriv ch hs).symm

/-- The supporting plane at a polytope, with strictness whenever even a
single squared distance changes. The coefficient uses ordered pairs. -/
theorem strict_support (u : Blocks P Q) (v : Vertices P) (m : mass P 0 = α)
    (reg : RegularAlong Y α P Q) (surf : Area P 0 (gauss (scaleFactor W)) μ) :
    value α Q ≤ value α P + formula (lift P Q) μ ∧
    (value α P + formula (lift P Q) μ ≤ value α Q →
      ∀ i j, ‖P i-P j‖ = ‖Q i-Q j‖) := by
  obtain ⟨der,co⟩ := initial_derivative u v m reg surf
  have e0 : obj α (lift P Q) 0 = value α P := congrArg (value α) (by funext i; simp [lift])
  have e1 : obj α (lift P Q) 1 = value α Q := congrArg (value α) (by funext i; simp [lift])
  constructor
  · have le := upper co der zero_lt_one le_rfl
    rw [e0,e1,div_one] at le
    linarith
  intro best i j
  by_contra fail
  have ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖Q i-Q j‖^2) := by
    intro eq
    exact fail ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (congrFun (congrFun eq i) j))
  have sc : StrictConcaveOn ℝ (Icc 0 1) (obj α (lift P Q)) :=
    strict_analytic u (by rw [←m];exact v.positive)
      (by rw [←m];exact mass_total v.inj _) (fun _ _ hp _ => v.inj hp) ne reg
  have lt := upper_strict sc der
  rw [e0,e1] at lt
  exact lt.not_ge best

#print axioms initial_derivative
#print axioms strict_support
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterEdgeWeights.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterCells WinterVariation WinterWinner
  WinterRadial WithLp WinterCurtain WinterSlice WinterLayer
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1450000

variable {V E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {P : V → E} {i j : V}

def projected (P : V → E) (i j : V) :=
  {y | strictPair P 0 i j (dropAxis (orth (P j-P i)) y)}

theorem projected_left (P : V → E) (i j : V) (x : WithLp 2 (E × F)) :
    x ∈ projected (left F P) i j ↔ x.fst ∈ projected P i j := by
  unfold projected
  simp only [mem_ofPred_eq,left_pair]
  simp only [dropAxis,orth,left_dist]
  simp [prod_inner_apply,left,real_inner_smul_left]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

/-- At a vertex configuration the offsets vanish. Each surface weight is a
Gaussian projection probability times the density at zero divided by edge length. -/
def weight (P : V → E) (i j : V) :=
  φ 0 * (stdGaussian E).real (projected P i j) / ‖P j-P i‖

variable [Fintype V]

omit [FiniteDimensional ℝ E] in
theorem projected_meas (P : V → E) (i j : V) : MeasurableSet (projected P i j) := by
  have h : MeasurableSet {x | strictPair P 0 i j x} := by
    simpa only [LinearIsometry.id_apply,zero_add] using
      patch_measurable P 0 i j 0 (LinearIsometry.id : E →ₗᵢ[ℝ] E)
  exact h.preimage (show Measurable (dropAxis (orth (P j-P i))) by
    apply Continuous.measurable; unfold dropAxis; fun_prop)

theorem weight_left (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (P : V → E) (i j : V) : weight (left F P) i j = weight P i j := by
  have he : projected (left F P) i j =
      (fun x => ofLp x) ⁻¹' (projected P i j ×ˢ (Set.univ : Set F)) := by
    ext x
    simp [projected_left]
  have hof : Measurable (fun x : WithLp 2 (E × F) => ofLp x) :=
    (MeasurableEquiv.toLp 2 (E × F)).symm.measurable
  unfold weight Measure.real
  rw [left_dist,he,←Measure.map_apply hof ((projected_meas P i j).prod MeasurableSet.univ),
    stdGaussian_pair,Measure.prod_prod,measure_univ,mul_one]

variable [DecidableEq V] [Nonempty V] {μ : V → V → Measure E}

theorem weight_eq (v : Vertices P) (ij : i ≠ j)
    (surf : Area P 0 (gauss (scaleFactor E)) μ) (fin : IsFiniteMeasure (μ i j)) :
    weight P i j = (μ i j).real univ := by
  have : Nontrivial E := ⟨P i,P j,v.inj.ne ij⟩
  obtain ⟨a,g⟩ := choose_axis v.inj
  have hp := fun k => (v.positive k).ne'
  have T := tested g hp ij (fun _ => 1) continuous_const
  rw [layer_eq_area g hp ij surf fin,integral_const,smul_eq_mul,mul_one] at T
  have win : (law g hp ij).win =
      (projected P i j).indicator (1 : E → ℝ) := by
    funext y
    have h : foot P 0 i j y = dropAxis (orth (P j-P i)) y := by
      simp [foot,splice]
    change ({x | strictPair P 0 i j x}.indicator (1 : E → ℝ) (foot P 0 i j y)) = _
    rw [h]
    by_cases H : strictPair P 0 i j (dropAxis (orth (P j-P i)) y)
    · exact (indicator_of_mem H _).trans (indicator_of_mem (show y ∈ projected P i j from H) (1 : E → ℝ)).symm
    · exact (indicator_of_notMem H _).trans (indicator_of_notMem (show y ∉ projected P i j from H) _).symm
  rw [win] at T
  simp only [Pi.zero_apply,sub_zero,zero_div,mul_one,integral_const_mul,
    integral_indicator_one (projected_meas P i j)] at T
  exact T.symm

theorem positive_iff (v : Vertices P) (ij : i ≠ j) :
    0 < weight P i j ↔ IsEdge P i j := by
  obtain ⟨μ,surf,fin,_⟩ := area_exists P 0 (scaleFactor E) v.inj
    (by unfold scaleFactor;positivity)
  rw [weight_eq v ij surf (fin i j)]
  constructor
  · intro pos
    apply Adjacent.edge
    refine ⟨ij,?_⟩
    by_contra e
    have z := surf.support i j ij
    rw [ae_iff] at z
    have hu : {x | ¬strictPair P 0 i j x} = Set.univ :=
      Set.eq_univ_of_forall fun x h => e ⟨x,h⟩
    rw [hu] at z
    simp [Measure.real_def,z] at pos
  · intro edge
    obtain ⟨_,x,hx⟩ := edge.adjacent v
    exact area_pos (x:=x) surf (fin i j) (sub_ne_zero.mpr (v.inj.ne ij.symm)) ij hx

#print axioms weight_left
#print axioms weight_eq
#print axioms positive_iff
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterReconstruction.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterCells WinterVariation WinterWinner
  WinterRadial WithLp
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1650000

variable {V E F Y Z : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [MeasurableSpace Z]
    {P : V → E} {Q : V → F}

/-- Ordered pairs, so this is one half the penalty on unordered edges. -/
def penalty (w : V → V → ℝ) (P : V → E) :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, w i j * ‖P i-P j‖^2)/4

theorem formula_eq (v : Vertices P) (Q : V → F)
    {μ : V → V → Measure (WithLp 2 (E × F))}
    (surf : Area (left F P) 0 (gauss (scaleFactor (WithLp 2 (E × F)))) μ)
    (fin : ∀ i j, IsFiniteMeasure (μ i j)) :
    formula (lift (left F P) (right E Q)) μ =
      penalty (weight P) Q - penalty (weight P) P := by
  unfold formula penalty
  rw [←sub_div,←Finset.sum_sub_distrib]
  apply congrArg (· / 4)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have ij := (Finset.mem_erase.mp hj).1.symm
  have e := test_endpoints (left F P) (right E Q)
  unfold rate
  rw [e.1,e.2,←weight_eq (v.left F) ij surf (fin i j),
    weight_left]
  simp only [left_dist,right_dist,mul_sub]

/-- The supporting plane in the original ambient spaces. No dimension or
rank condition is imposed on the competitor Q, which may have collisions. -/
theorem supporting_plane (v : Vertices P)
    (reg : RegularAlong Y (angle P) (left F P) (right E Q)) :
    value (angle P) Q ≤ width P + (penalty (weight P) Q - penalty (weight P) P) ∧
    (width P + (penalty (weight P) Q - penalty (weight P) P) ≤ value (angle P) Q →
      ∀ i j, ‖P i-P j‖ = ‖Q i-Q j‖) := by
  obtain ⟨μ,surf,fin,_⟩ := area_exists (left F P) 0 (scaleFactor (WithLp 2 (E × F)))
    (v.left F).inj (by unfold scaleFactor;positivity)
  have sup := strict_support (both P Q) (v.left F) ((mass_left F P).trans (angle_eq P).symm)
    reg surf
  rw [formula_eq v Q surf fin,value_left,value_right,←width_eq v] at sup
  simpa only [left_dist,right_dist] using sup

omit [BorelSpace F] [MeasurableSpace F] [FiniteDimensional ℝ F] [InnerProductSpace ℝ F] in
theorem penalty_le (v : Vertices P)
    (h : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖) :
    penalty (weight P) Q ≤ penalty (weight P) P := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j hj => ?_
  have ij := (Finset.mem_erase.mp hj).1.symm
  by_cases pos : 0 < weight P i j
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (h i j ((positive_iff v ij).mp pos)) _) pos.le
  have h0 : 0 ≤ weight P i j :=
    div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) measureReal_nonneg) (norm_nonneg _)
  rw [le_antisymm (not_lt.mp pos) h0,zero_mul,zero_mul]

/-- G. The one-sided edge budget problem. Optimality is forced by the
normal cone probabilities of P. Equality determines the entire labeled hull. -/
theorem one_sided (v : Vertices P)
    (h : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖)
    (reg : RegularAlong Y (angle P) (left F P) (right E Q)) :
    value (angle P) Q ≤ value (angle P) P ∧
      (value (angle P) P ≤ value (angle P) Q →
        ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i) := by
  obtain ⟨le,uniq⟩ := supporting_plane v reg
  have hp := penalty_le v h
  rw [←width_eq v]
  exact ⟨by linarith,fun best => hull_isometry (uniq (by linarith))⟩

/-- D. No edge constraints and no equality of normal cone probabilities are
needed when the weights enter the objective as an explicit quadratic penalty. -/
theorem penalized (v : Vertices P)
    (reg : RegularAlong Y (angle P) (left F P) (right E Q)) :
    value (angle P) Q - penalty (weight P) Q ≤ value (angle P) P - penalty (weight P) P ∧
      (value (angle P) P - penalty (weight P) P ≤ value (angle P) Q - penalty (weight P) Q →
        ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i) := by
  obtain ⟨le,uniq⟩ := supporting_plane v reg
  rw [←width_eq v]
  exact ⟨by linarith,fun best => hull_isometry (uniq (by linarith))⟩

/-- W. Normal cone probabilities and edge data determine a labeled isometry,
subject only to the analytic chart construction in the open interval. -/
theorem reconstruct (v : Vertices P) (w : Vertices Q) (hm : angle P = angle Q)
    (edges : ∀ i j, IsEdge P i j ↔ IsEdge Q i j)
    (len : ∀ i j, IsEdge P i j → ‖P i-P j‖ = ‖Q i-Q j‖)
    (forward : RegularAlong Y (angle P) (left F P) (right E Q))
    (reverse : RegularAlong Z (angle P) (right E Q) (left F P)) :
    ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i := by
  rw [angle_eq P,angle_eq Q] at hm
  rw [angle_eq P] at forward reverse
  exact rigidity_equal v w hm edges len forward reverse

#print axioms supporting_plane
#print axioms one_sided
#print axioms penalized
#print axioms reconstruct
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterFirstDirection.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterCells WinterVariation WinterWinner
  WinterRadial WithLp WinterEndpoint
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
set_option maxHeartbeats 1450000
variable {V E F : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    {P : V → E} {Q : V → F}

theorem boundary [Nontrivial E] {R : V → E} {α : V → ℝ} {μ : V → V → Measure E}
    (u : Blocks P R) (v : Vertices P) (m : mass P 0 = α)
    (surf : Area P 0 (gauss (scaleFactor E)) μ) :
    HasDerivWithinAt (obj α (lift P R)) (formula (lift P R) μ) (Ici 0) 0 := by
  obtain ⟨b,l,_⟩ := path_exists (α:=α) u (by rw [←m];exact v.positive)
    (by rw [←m];exact mass_total v.inj _) (fun _ _ hp _ => v.inj hp)
  have e : lift P R 0 = P := by funext i;simp [lift]
  have init : Tendsto (WinterVariation.slope l) (𝓝[>] 0) (𝓝 (formula (lift P R) μ)) := by
    refine limit_formula (by rw [e];exact v) ?_ (anchor v m l) (by rwa [e])
    intro s hs
    obtain ⟨_,q,L,mat,_⟩ := WinterShift.surface_sheet l hs
    exact slope_sheet q L mat
  have co : ContinuousOn (obj α (lift P R)) (Icc 0 1) :=
    (value_cont l.pos l.unit).comp_continuousOn l.cont
  have inside : I ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT zero_lt_one
  refine hasDerivWithinAt_Ici_of_tendsto_deriv ?_
    ((co 0 (left_mem_Icc.mpr zero_le_one)).mono Ioo_subset_Icc_self)
    inside ?_
  · intro s hs
    exact (WinterShift.actual_first l hs).differentiableAt.differentiableWithinAt
  · apply init.congr'
    filter_upwards [inside] with s hs
    exact (WinterShift.actual_first l hs).deriv.symm

/-- No concavity or volume bound is assumed. The second configuration
may have repetitions, and may live in a different Euclidean space. -/
theorem first_direction [Nontrivial V] (v : Vertices P) (Q : V → F) :
    HasDerivWithinAt (obj (angle P) (lift (left F P) (right E Q)))
      (penalty (weight P) Q - penalty (weight P) P) (Ici 0) 0 := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne V
  have : Nontrivial (WithLp 2 (E × F)) :=
    ⟨left F P i,left F P j,(v.left F).inj.ne hij⟩
  obtain ⟨μ,surf,fin,_⟩ := area_exists (left F P) 0 (scaleFactor (WithLp 2 (E × F)))
    (v.left F).inj (by unfold scaleFactor;positivity)
  rw [← formula_eq v Q surf fin]
  exact boundary (both P Q) (v.left F) ((mass_left F P).trans (angle_eq P).symm) surf

theorem contraction_sign [Nontrivial V] (v : Vertices P)
    (h : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖) :
    ∃ d : ℝ, d ≤ 0 ∧ HasDerivWithinAt (obj (angle P) (lift (left F P) (right E Q)))
      d (Ici 0) 0 := ⟨_,sub_nonpos.mpr (penalty_le v h),first_direction v Q⟩

#print axioms boundary
#print axioms first_direction
#print axioms contraction_sign
end WinterBridge
end
end

/- Source file Formal/Lean/WinterFirstSign.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterCells WinterVariation WinterWinner
  WinterRadial WithLp WinterEndpoint
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
set_option maxHeartbeats 1450000
variable {V E F : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    {P : V → E} {Q : V → F}

omit [BorelSpace F] [MeasurableSpace F] [FiniteDimensional ℝ F] [InnerProductSpace ℝ F] in
theorem penalty_strict (v : Vertices P)
    (h : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖)
    (strict : ∃ i j, IsEdge P i j ∧ ‖Q i-Q j‖ < ‖P i-P j‖) :
    penalty (weight P) Q < penalty (weight P) P := by
  have cmp (i j) (hj : j ∈ Finset.univ.erase i) :
      weight P i j * ‖Q i-Q j‖^2 ≤ weight P i j * ‖P i-P j‖^2 := by
    have ij := (Finset.mem_erase.mp hj).1.symm
    by_cases pos : 0 < weight P i j
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (h i j ((positive_iff v ij).mp pos)) _) pos.le
    have h0 : 0 ≤ weight P i j :=
      div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) measureReal_nonneg) (norm_nonneg _)
    rw [le_antisymm (not_lt.mp pos) h0,zero_mul,zero_mul]
  obtain ⟨i,j,e,lt⟩ := strict
  have p := (positive_iff v e.1).mpr e
  apply div_lt_div_of_pos_right _ (by norm_num)
  refine Finset.sum_lt_sum (fun k _ => Finset.sum_le_sum (cmp k))
    ⟨i,Finset.mem_univ _,Finset.sum_lt_sum (cmp i) ⟨j,Finset.mem_erase.mpr
      ⟨e.1.symm,Finset.mem_univ _⟩,?_⟩⟩
  exact mul_lt_mul_of_pos_left ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr lt) p

theorem stationary_edges [Nontrivial V] (v : Vertices P)
    (h : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ = ‖P i-P j‖) :
    HasDerivWithinAt (obj (angle P) (lift (left F P) (right E Q))) 0 (Ici 0) 0 := by
  have same : penalty (weight P) Q = penalty (weight P) P := by
    unfold penalty
    apply congrArg (· / 4)
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    have ij := (Finset.mem_erase.mp hj).1.symm
    by_cases pos : 0 < weight P i j
    · rw [h i j ((positive_iff v ij).mp pos)]
    have h0 : 0 ≤ weight P i j :=
      div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _) measureReal_nonneg) (norm_nonneg _)
    rw [le_antisymm (not_lt.mp pos) h0,zero_mul,zero_mul]
  simpa only [same,sub_self] using first_direction v Q

/-- A strict loss on a right neighborhood of zero. No global
concavity or Poincaré inequality is required. -/
theorem local_loss (v : Vertices P)
    (h : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖)
    (strict : ∃ i j, IsEdge P i j ∧ ‖Q i-Q j‖ < ‖P i-P j‖) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      obj (angle P) (lift (left F P) (right E Q)) t < width P := by
  have : Nontrivial V := by
    obtain ⟨i,j,e,_⟩ := strict
    exact ⟨i,j,e.1⟩
  have d := first_direction v Q
  have lim := (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp
    (d.mono Ioi_subset_Ici_self)
  have neg := sub_neg.mpr (penalty_strict v h strict)
  have start : obj (angle P) (lift (left F P) (right E Q)) 0 = width P := by
    unfold obj
    rw [show lift (left F P) (right E Q) 0 = left F P by funext i; simp [lift],
      value_left,width_eq v]
  filter_upwards [lim.eventually (gt_mem_nhds neg),self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field,sub_zero,start] at ht
  exact sub_neg.mp (by simpa only [zero_mul] using (div_lt_iff₀ (show 0 < t from ht0)).mp ht)

#print axioms penalty_strict
#print axioms stationary_edges
#print axioms local_loss
end WinterBridge
end
end

/- Source file Formal/Lean/WinterBulkFromCuts.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterWinner WinterVariation Winter.Fibres
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
set_option maxHeartbeats 850000
variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

open WinterStar WinterVolume

/-- Only compact cubes enter these certificates. Potentials are C¹ on
the ambient space and no global integrability hypothesis is needed here. -/
def CutOn (r : V → W) (b : V → ℝ) : Prop :=
  ∀ (k : ℕ) (e f : Fin k → V), Edges e f →
    ∀ (n : ℕ) (U : V → W → ℝ), (∀ i, ContDiff ℝ 1 (U i)) →
      ∀ t : ℕ, Nonempty (CutCore V W (V → ℝ)
        (fun c => ∑ u, ∫ x in box W t,
          (U (e u) x - U (f u) x + edge e f c u)^2 ∂ν r b (e u) (f u) n)
        (∑ u, ∫ x in box W t, WinterInterface.energy
          (fun y => U (e u) y - U (f u) y) x ∂ν r b (e u) (f u) n))

omit [DecidableEq V] in
theorem bulk_of_cut {r : V → W} {b : V → ℝ} (C : CutOn r b) : Bulk r b := by
  intro k e f L n F H sq dg
  obtain ⟨U,hu,h⟩ := H
  have E : F = fun u x => U (e u) x - U (f u) x := funext fun u => funext (h u)
  have lin (u : Fin k) : Integrable (F u) (ν r b (e u) (f u) n) := by
    have := finite_weight r b (e u) (f u) n
    have hc : Continuous (F u) := by
      rw [E]
      exact (hu (e u)).continuous.sub (hu (f u)).continuous
    refine ((integrable_const (1:ℝ)).add (sq u)).mono' hc.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    change ‖F u x‖ ≤ 1 + F u x ^ 2
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (F u x + 1)],
      by nlinarith [sq_nonneg (F u x - 1)]⟩
  apply exhaustion (cubeExhaust W) (edgeLinear e f) (fun u => ν r b (e u) (f u) n)
    F (fun u => WinterInterface.energy (F u))
    (fun u => finite_weight _ _ _ _ _) lin sq dg
  intro t
  rw [E]
  obtain ⟨B⟩ := C k e f L n U hu t
  exact cut_cube B

omit [DecidableEq V] in
theorem estimate_of_cut
    (H : ∀ (r : V → W) (b : V → ℝ), Function.Injective r →
      (∀ k, mass r b k ≠ 0) → CutOn r b) :
    Estimate V W :=
  fun r b inj pos => bulk_of_cut (H r b inj pos)

#print axioms bulk_of_cut
#print axioms estimate_of_cut

end WinterBridge
end
end

/- Source file Formal/Lean/WinterFromCubes.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterCells WinterVariation WinterWinner
  WinterRadial WithLp WinterEndpoint
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
set_option maxHeartbeats 1450000
variable {V E F : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    {P : V → E} {Q : V → F}

def Cubes (V E : Type) [Fintype V] [Nonempty V] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] :=
  ∀ (r : V → E) (b : V → ℝ), Function.Injective r →
      (∀ k, mass r b k ≠ 0) → CutOn r b

theorem strict_of_cubes (H : Cubes V E) {α : V → ℝ} {R : V → E}
    (u : Blocks P R) (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (inj : ∀ i j, P i = P j → R i = R j → i = j)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖R i-R j‖^2)) :
    StrictConcaveOn ℝ (Icc 0 1) (fun s => value α (lift P R s)) :=
  strict (estimate_of_cut H) u ha hs inj ne

theorem one_of_cubes [Nontrivial V] (H : Cubes V (WithLp 2 (E × F))) (v : Vertices P)
    (h : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖) :
    value (angle P) Q ≤ value (angle P) P ∧
      (value (angle P) P ≤ value (angle P) Q →
        ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i) := by
  obtain ⟨i,j,hij⟩ := exists_pair_ne V
  have : Nontrivial (WithLp 2 (E × F)) :=
    ⟨left F P i,left F P j,(v.left F).inj.ne hij⟩
  exact one_sided v h (along (estimate_of_cut H) _ _ _)

/-- The input on the cubes is independent of the two polytopes.
No slope hypothesis, choice of maximizers or interface test is required. -/
theorem winter_of_cubes (H : Cubes V (WithLp 2 (E × F)))
    (v : Vertices P) (w : Vertices Q) (hm : angle P = angle Q)
    (edges : ∀ i j, IsEdge P i j ↔ IsEdge Q i j)
    (len : ∀ i j, IsEdge P i j → ‖P i-P j‖ = ‖Q i-Q j‖) :
    ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i := by
  rw [angle_eq P,angle_eq Q] at hm
  exact hull (estimate_of_cut H) v w hm (fun i j e => (len i j e).ge)
    (fun i j e => (len i j ((edges i j).mpr e)).le)

#print axioms strict_of_cubes
#print axioms one_of_cubes
#print axioms winter_of_cubes
end WinterBridge
end
end

/- Source file Formal/Lean/WinterActualEstimate.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterBridge WinterWedge WinterCurtain
  WinterTriangle WinterVolume WinterHilbert
open scoped RealInnerProductSpace
noncomputable section
open WinterIntegral
namespace WinterHilbert.Cube
open WinterBochner
set_option maxHeartbeats 1500000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable {E : Type} [Fintype E] (D : Cube V E W) (g f : V → W → ℝ)

open WinterPolynomial
theorem realise_solver : D.Realised (D.solver (D.B D.β_cont)) := by
  intro u
  refine ⟨poly (W:=W) D.t coeff u.2,(fun i => poly_smooth D.t coeff u.2 i 3),
    (fun i => poly_wall D.t coeff u.2 i),D.solver_grad _ u,?_⟩
  rw [D.projected_split]
  exact D.solver_T _ u

#print axioms realise_solver
end WinterHilbert.Cube

namespace WinterBridge
set_option maxHeartbeats 1500000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

theorem actual_cut (r : V → W) (b : V → ℝ) : CutOn r b := by
  intro k e f pairs n U hU t
  let D : Cube V (Fin k) W := ⟨r,b,n,t,e,f,pairs⟩
  exact ⟨D.certificate _ D.realise_solver hU⟩

theorem volume_final (r : V → W) (b : V → ℝ) : Bulk r b :=
  bulk_of_cut (actual_cut r b)

theorem cubes_final : Cubes V W := fun r b _ _ => actual_cut r b

theorem estimate_final : Estimate V W := fun r b _ _ => volume_final r b

#print axioms actual_cut
#print axioms volume_final
#print axioms cubes_final
#print axioms estimate_final
end WinterBridge
end
end

/- Source file Formal/Lean/WinterConclusions.lean -/
section
open Set MeasureTheory ProbabilityTheory Filter Topology WinterCells WinterVariation WinterWinner
  WinterRadial WithLp WinterEndpoint
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
set_option maxHeartbeats 1450000
variable {V E F : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F]
    {P : V → E} {Q : V → F}

theorem strict_final {α : V → ℝ} {R : V → E}
    (u : Blocks P R) (ha : ∀ i, 0 < α i) (hs : ∑ i, α i = 1)
    (inj : ∀ i j, P i = P j → R i = R j → i = j)
    (ne : (fun i j => ‖P i-P j‖^2) ≠ (fun i j => ‖R i-R j‖^2)) :
    StrictConcaveOn ℝ (Icc 0 1) (fun s => value α (lift P R s)) :=
  strict_of_cubes cubes_final u ha hs inj ne

theorem one_final [Nontrivial V] (v : Vertices P)
    (h : ∀ i j, IsEdge P i j → ‖Q i-Q j‖ ≤ ‖P i-P j‖) :
    value (angle P) Q ≤ value (angle P) P ∧
      (value (angle P) P ≤ value (angle P) Q →
        ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i) :=
  one_of_cubes cubes_final v h

theorem winter_final
    (v : Vertices P) (w : Vertices Q) (hm : angle P = angle Q)
    (edges : ∀ i j, IsEdge P i j ↔ IsEdge Q i j)
    (len : ∀ i j, IsEdge P i j → ‖P i-P j‖ = ‖Q i-Q j‖) :
    ∃ T : poly P ≃ᵢ poly Q, ∀ i, T (pt P i) = pt Q i :=
  winter_of_cubes cubes_final v w hm edges len

#print axioms strict_final
#print axioms one_final
#print axioms winter_final
end WinterBridge
end
end

/- Source file Formal/Lean/WinterAmbient.lean -/
section
open Set WinterCells WinterVariation WinterWinner WinterRadial WinterEndpoint
open scoped RealInnerProductSpace
namespace WinterBridge
set_option maxHeartbeats 1500000
variable {V E : Type} [Nonempty V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P Q : V → E}

theorem ambient (h : ∀ i j, dist (P i) (P j) = dist (Q i) (Q j)) :
    ∃ e : E ≃ᵢ E, ∀ i, e (P i) = Q i := by
  classical
  let o := Classical.arbitrary V
  let u := fun i => (P i - P o, Q i - Q o)
  let G := Submodule.span ℝ (range u)
  have gram : ∀ x y : E × E, x ∈ G → y ∈ G → ⟪x.1,y.1⟫ = ⟪x.2,y.2⟫ := by
    intro x y hx hy
    refine Submodule.span_induction₂ (p := fun a b _ _ => ⟪a.1,b.1⟫ = ⟪a.2,b.2⟫)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      simp only [u]
      have hh := norm_sub_sq_real (P i-P o) (P j-P o)
      have hk := norm_sub_sq_real (Q i-Q o) (Q j-Q o)
      simp only [dist_eq_norm] at h
      rw [sub_sub_sub_cancel_right, h i j, h i o, h j o] at hh
      rw [sub_sub_sub_cancel_right] at hk
      linarith
    · simp
    · simp
    · intro a b c _ _ _ l r
      simp [inner_add_left, l, r]
    · intro a b c _ _ _ l r
      simp [inner_add_right, l, r]
    · intro t a b _ _ l
      simp [real_inner_smul_left, l]
    · intro t a b _ _ l
      simp [real_inner_smul_right, l]
  let f := (LinearMap.fst ℝ E E).comp G.subtype
  let g := (LinearMap.snd ℝ E E).comp G.subtype
  have hn (x : G) : ‖g x‖ = ‖f x‖ := by
    have hh : ⟪f x,f x⟫ = ⟪g x,g x⟫ := gram x x x.property x.property
    simp only [real_inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (f x), norm_nonneg (g x)]
  have fi : Function.Injective f := by
    intro x y he
    have hg := hn (x-y)
    rw [map_sub, map_sub, he, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at hg
    exact Subtype.ext (Prod.ext he hg)
  let a := LinearEquiv.ofInjective f fi
  let L : f.range →ₗᵢ[ℝ] E :=
    { g.comp a.symm.toLinearMap with
      norm_map' := by
        intro z
        change ‖g (a.symm z)‖ = ‖z‖
        rw [hn, show f (a.symm z) = z.val from LinearEquiv.ofInjective_symm_apply f z]
        rfl }
  have sv : Function.Surjective L.extend :=
    LinearMap.surjective_of_injective (f := L.extend.toLinearMap) L.extend.injective
  let e := LinearIsometryEquiv.ofSurjective L.extend sv
  refine ⟨((IsometryEquiv.addRight (-P o)).trans e.toIsometryEquiv).trans
    (IsometryEquiv.addRight (Q o)), fun i => ?_⟩
  let z : G := ⟨u i, Submodule.subset_span (mem_range_self i)⟩
  have hz : L.extend (a z).val = g z := by
    rw [L.extend_apply]
    change g (a.symm (a z)) = g z
    rw [a.symm_apply_apply]
  change L.extend (P i + -P o) + Q o = Q i
  change L.extend (P i-P o) = Q i-Q o at hz
  rw [← sub_eq_add_neg, hz, sub_add_cancel]

#print axioms ambient
end WinterBridge
end

/- Source file Formal/Lean/WinterFaceBridge.lean -/
section
open Set MeasureTheory WinterCells WinterVariation WinterEndpoint Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
set_option maxHeartbeats 1450000
variable {V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {P Q : V → E}

/-- Exactly two specified labels in a supporting plane with nonzero normal. -/
def faceEdge (P : V → E) (i j : V) :=
  i ≠ j ∧ ∃ x : E, ∃ c : ℝ, x ≠ 0 ∧ ∀ k,
    ⟪x,P k⟫ ≤ c ∧ ((k = i ∨ k = j) ↔ ⟪x,P k⟫ = c)

theorem face_equiv (dim : 2 ≤ Module.finrank ℝ E) (v : Vertices P) (i j : V) :
    faceEdge P i j ↔ IsEdge P i j := by
  constructor
  · rintro ⟨ne,x,c,_,h⟩
    apply Adjacent.edge
    refine ⟨ne,x,?_⟩
    simp only [strictPair,Pi.zero_apply,add_zero]
    have hi := (h i).2.mp (Or.inl rfl)
    have hj := (h j).2.mp (Or.inr rfl)
    rw [real_inner_comm x (P i),real_inner_comm x (P j),hi,hj]
    refine ⟨rfl,fun k ki kj => ?_⟩
    rw [real_inner_comm]
    exact lt_of_le_of_ne (h k).1 (fun e => ((h k).2.mpr e).elim ki kj)
  · intro a
    obtain ⟨ne,x,h⟩ := IsEdge.adjacent v a
    simp only [strictPair,Pi.zero_apply,add_zero] at h
    refine ⟨ne,?_⟩
    by_cases nx : x = 0
    · have only (k : V) : k = i ∨ k = j := by
        by_contra! hne
        have t := h.2 k hne.1 hne.2
        simp [nx] at t
      have u : P i-P j ≠ 0 := sub_ne_zero.mpr (v.inj.ne ne)
      let S := (ℝ ∙ (P i-P j))ᗮ
      have d := (ℝ ∙ (P i-P j)).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton u] at d
      have : Nontrivial S := Module.finrank_pos_iff.mp (by unfold S; omega : 0 < Module.finrank ℝ S)
      obtain ⟨y,hy⟩ := exists_ne (0 : S)
      have hY : ⟪P i-P j,(y:E)⟫ = 0 :=
        mem_orthogonal_singleton_iff_inner_right.mp y.property
      rw [inner_sub_left,sub_eq_zero,real_inner_comm (y:E) (P i),real_inner_comm (y:E) (P j)] at hY
      refine ⟨y,⟪(y:E),P j⟫,fun he => hy (Subtype.ext he),fun k => ?_⟩
      rcases only k with rfl|rfl <;> simp [hY]
    · refine ⟨x,⟪P i,x⟫,nx,fun k => ?_⟩
      rw [real_inner_comm (P k) x]
      by_cases ki : k = i
      · simp [ki]
      by_cases kj : k = j
      · simp [kj,h.1]
      exact ⟨(h.2 k ki kj).le,⟨fun e => (e.elim ki kj).elim,fun e => ((h.2 k ki kj).ne e).elim⟩⟩

omit [FiniteDimensional ℝ E] in
theorem image_poly (T : E ≃ᵢ E) (eq : ∀ i, T (P i) = Q i) : T '' poly P = poly Q := by
  let L : E →ᵃ[ℝ] E := T.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  change L '' convexHull ℝ (range P) = convexHull ℝ (range Q)
  rw [AffineMap.image_convexHull,←range_comp,show L ∘ P = Q from funext eq]

#print axioms face_equiv
#print axioms image_poly
end WinterBridge
end
end

/- Source file Formal/Lean/WinterExposure.lean -/
section

open Set
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
variable {V E : Type} [Finite V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {v : V → E}

/-- Each extreme point of a finitely generated convex hull can be strictly
separated from the convex hull of all other generators. -/
theorem vertices_of_extreme
    (h : (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v)
    (inj : Function.Injective v) : Vertices v := by
  intro i
  have exti : v i ∈ (convexHull ℝ (Set.range v)).extremePoints ℝ := by
    rw [h]
    exact mem_range_self i
  let s := Set.range v \ {v i}
  have compact : IsCompact (convexHull ℝ s) :=
    ((Set.finite_range v).sdiff).isCompact_convexHull ℝ
  have outside : v i ∉ convexHull ℝ s := by
    have H := ((convex_convexHull ℝ _).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp exti).2
    have sub : s ⊆ convexHull ℝ (Set.range v) \ {v i} := fun _ hx =>
      ⟨subset_convexHull ℝ _ hx.1,hx.2⟩
    exact fun hb => H (convexHull_mono sub hb)
  obtain ⟨f,c,below,above⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ s) compact.isClosed outside
  refine ⟨(InnerProductSpace.toDual ℝ E).symm f, ?_⟩
  intro j hj
  have hj' : v j ∈ s := ⟨mem_range_self j,inj.ne hj⟩
  rw [real_inner_comm,InnerProductSpace.toDual_symm_apply,
    real_inner_comm _ (v i),InnerProductSpace.toDual_symm_apply]
  exact (below _ (subset_convexHull ℝ _ hj')).trans above

#print axioms vertices_of_extreme
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterSolid.lean -/
section
open Set MeasureTheory WinterCells WinterVariation WinterEndpoint
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBridge
set_option maxHeartbeats 1450000
variable {V E : Type} [Fintype V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {P Q : V → E}

/-- Distinct labels exhausting the extreme points of a solid convex hull. -/
def Solid (P : V → E) := Function.Injective P ∧
  (_root_.interior (poly P)).Nonempty ∧ (poly P).extremePoints ℝ = range P

omit [Fintype V] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Solid.labels (h : Solid P) : Nonempty V := by
  by_contra no
  have em : range P = ∅ := by
    ext x;exact iff_of_false (fun ⟨i,_⟩ => no ⟨i⟩) (notMem_empty _)
  have he := h.2.1
  simp [poly,em] at he

theorem solid_dist (dim : 2 ≤ Module.finrank ℝ E) (p : Solid P) (q : Solid Q)
    (edges : ∀ i j, faceEdge P i j ↔ faceEdge Q i j)
    (len : ∀ i j, faceEdge P i j → dist (P i) (P j) = dist (Q i) (Q j))
    (ang : ∀ i, angle P i = angle Q i) : ∀ i j, dist (P i) (P j) = dist (Q i) (Q j) := by
  classical
  have := p.labels
  have v := vertices_of_extreme p.2.2 p.1
  have w := vertices_of_extreme q.2.2 q.1
  obtain ⟨T,eq⟩ := winter_final v w (funext ang)
    (fun i j => (face_equiv dim v i j).symm.trans ((edges i j).trans (face_equiv dim w i j)))
    (fun i j h => by simpa only [dist_eq_norm] using len i j ((face_equiv dim v i j).mpr h))
  intro i j
  have H := T.dist_eq (pt P i) (pt P j)
  rw [eq,eq] at H
  exact H.symm

theorem solid_rigidity (dim : 2 ≤ Module.finrank ℝ E) (p : Solid P) (q : Solid Q)
    (edges : ∀ i j, faceEdge P i j ↔ faceEdge Q i j)
    (len : ∀ i j, faceEdge P i j → dist (P i) (P j) = dist (Q i) (Q j))
    (ang : ∀ i, angle P i = angle Q i) :
    ∃ T : E ≃ᵢ E, (∀ i, T (P i) = Q i) ∧ T '' poly P = poly Q := by
  have := p.labels
  obtain ⟨T,eq⟩ := ambient (solid_dist dim p q edges len ang)
  exact ⟨T,eq,image_poly T eq⟩

#print axioms solid_rigidity
#print axioms Solid.labels
#print axioms solid_dist
end WinterBridge
end
end

/- Source file Formal/Lean/WinterCross.lean -/
section
open Set WinterBridge WinterEndpoint
open scoped RealInnerProductSpace
noncomputable section
namespace WinterCross
abbrev E := EuclideanSpace ℝ (Fin 3)
variable {n : ℕ}

def supp (a : Fin n → E) (F : Finset (Fin n)) : Prop :=
  ∃ u : E, u ≠ 0 ∧ ∀ j, ⟪u,a j⟫ ≤ 0 ∧ (j ∈ F ↔ ⟪u,a j⟫ = 0)

def mixed (a : Fin n → E) (x : E) (F : Finset (Fin n)) : Prop :=
  (∃ j ∈ F, ⟪x,a j⟫ < 0) ∧ (∃ k ∈ F, 0 < ⟪x,a k⟫)

def near (a : Fin n → E) (i j : Fin n) : Prop := i ≠ j ∧ supp a {i,j}

structure Rays (a : Fin n → E) (i : Fin n) (h : E) : Prop where
  center : a i = 0
  pos : ∀ j, j ≠ i → 0 < ⟪h,a j⟫
  separate : ∀ j k, i ≠ j → k ≠ i → k ≠ j → a k ∉ Submodule.span ℝ ({a j} : Set E)
  full : ∀ u : E, (∀ j, ⟪u,a j⟫ = 0) → u = 0

def generic (a : Fin n → E) (i : Fin n) (x : E) : Prop :=
  ∀ j, j ≠ i → ⟪x,a j⟫ ≠ 0

#print axioms Rays
end WinterCross
end
end
