module
/- Daniel Kanaan, Winter Lean supplement 1.0.0. Lean module port.
   Files grouped in sections. Imports and visibility adapted for Lean 4.36.0. -/
public import Formal.Group18
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Formal.Group15

@[expose] public section

/- Source file Formal/Lean/WinterPairRegular.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterBridge WinterWedge WinterCurtain
  WinterTriangle WinterVolume WinterHilbert
open scoped RealInnerProductSpace
noncomputable section
namespace WinterIntegral
open WinterBochner
set_option maxHeartbeats 1500000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable (r : V → W) (b : V → ℝ) (n t : ℕ)
variable (g : V → W → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))

omit [MeasurableSpace W] [BorelSpace W] [Fintype V] [Nonempty V] in
lemma vg {g : V → W → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i)) (i : V) :
    Continuous (fun x => velocities g x i) :=
  grad_cont ((hg i).of_le (by norm_num))

omit [MeasurableSpace W] [BorelSpace W] in
lemma co {g : V → W → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i)) (i j : V) :
    Continuous (fun x => operator r b n x (velocities g x) (laps g x) i j) :=
  ((negLap_cont (hg i)).sub (negLap_cont (hg j))).add
    (((smooth r b n i j).continuous_fderiv (by norm_num)).clm_apply ((vg hg i).sub (vg hg j)))

omit [MeasurableSpace W] [BorelSpace W] in
lemma cr {g : V → W → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i)) (i j : V) :
    Continuous (pairR r b n g i j) := by
  let Y := fun x => table r n (velocities g x)
  have hc (i k) : Continuous (fun x => Y x i k) := (q r n k).continuous.comp (vg hg i)
  have hm (i) : Continuous (fun x => mean (p r b n x) (Y x) i) :=
    continuous_finsetSum _ fun k _ => (p_smooth _ _ _ _).continuous.mul (hc i k)
  unfold pairR
  simp_rw [residual_eq]
  unfold WinterPair.variance
  refine continuous_const.mul (continuous_finsetSum _ fun k _ =>
    (p_smooth r b n k).continuous.mul ?_)
  change Continuous (fun x => (Y x i k - Y x j k -
    (mean (p r b n x) (Y x) i - mean (p r b n x) (Y x) j))^2)
  exact (((hc i k).sub (hc j k)).sub ((hm i).sub (hm j))).pow _

omit [MeasurableSpace W] [BorelSpace W] in
lemma cp {g : V → W → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i)) (i j : V) :
    Continuous (pairP r b n g i j) := by
  have ct (i) : Continuous (fun x => rowT r b n g x i) :=
    continuous_finsetSum _ fun k _ => (p_smooth _ _ _ _).continuous.mul (co r b n hg i k)
  exact ((ct i).sub (ct j)).pow _

theorem pair_int (F : V → V → W → ℝ) (h : ∀ i j, Continuous (F i j)) (i j : V) :
    IntegrableOn (F i j) (box W t) (ν r b i j n) := by
  have := finite_weight r b i j n
  exact (h i j).continuousOn.integrableOn_compact (box_compact _)

#print axioms co
#print axioms cr
#print axioms cp
#print axioms pair_int
end WinterIntegral
end
end

/- Source file Formal/Lean/WinterPhysicalScalar.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterBridge WinterWedge WinterCurtain
  WinterTriangle WinterVolume WinterHilbert
open scoped RealInnerProductSpace
noncomputable section
namespace WinterIntegral
open WinterBochner
set_option maxHeartbeats 1500000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable (r : V → W) (b : V → ℝ) (n t : ℕ)
variable (g : V → W → ℝ) (hg : ∀ i, ContDiff ℝ 2 (g i))

omit [MeasurableSpace W] [BorelSpace W] [Fintype V] [Nonempty V] in
lemma cg {g : V → W → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i)) (i j : V) :
    Continuous (pairG g i j) :=
  ((vg hg i).sub (vg hg j)).norm.pow _

omit [MeasurableSpace W] [BorelSpace W] [Fintype V] [Nonempty V] in
lemma ch {g : V → W → ℝ} (hg : ∀ i, ContDiff ℝ 2 (g i)) (i j : V) :
    Continuous (pairH g i j) :=
  hessSq_cont ((hg i).sub (hg j))

omit [Nonempty V] [BorelSpace W] in
theorem total {F H G D : V → V → W → ℝ}
    (eq : ∀ i j, (∫ x in box W t, F i j x ∂ν r b i j n) =
      (∫ x in box W t, G i j x ∂ν r b i j n) +
      (∫ x in box W t, H i j x ∂ν r b i j n) +
       ∫ x in box W t, D i j x ∂ν r b i j n) :
    avg r b n t F = avg r b n t G + avg r b n t H + avg r b n t D := by
  simp only [avg,eq,Finset.sum_add_distrib,add_div]

def of_bo (hg : ∀ i, ContDiff ℝ 2 (g i))
    (eq : ∀ i j, (∫ x in box W t, pairT r b n g i j x ∂ν r b i j n) =
      (∫ x in box W t, pairG g i j x ∂ν r b i j n) +
      (∫ x in box W t, pairH g i j x ∂ν r b i j n) +
       ∫ x in box W t, pairR r b n g i j x ∂ν r b i j n) :
    Scalar V W (avg r b n t (pairG g)) (avg r b n t (pairP r b n g)) := by
  let v (x : W) := common r b n x (velocities g x) (laps g x)
  let Y (x : W) := table r n (velocities g x)
  let p' := p r b n
  have E1 (x) : normSq (p' x) (step (v x) (Y x)) = meanAt r b n (pairT r b n g) x := by
    unfold meanAt pairT
    simp_rw [operator_eq]
    rfl
  have E2 (x) : curv (p' x) (Y x) = meanAt r b n (pairR r b n g) x :=
    (curvature_eq r b n x (velocities g x)).symm
  have E3 (x) : normSq (p' x) (proj (p' x) (step (v x) (Y x))) =
      meanAt r b n (pairP r b n g) x := by
    unfold meanAt pairP rowT
    simp_rw [operator_eq]
    rfl
  have cs (i j) : Continuous (pairT r b n g i j) := (co r b n hg i j).pow _
  refine ⟨ambient W n t,p',v,Y,avg r b n t (pairH g),?_,
    ae_of_all _ fun x => ⟨sum_p r b n x,fun i => (p_pos r b n x i).le⟩,?_,?_,?_,?_,?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      integral_nonneg (fun x => hessSq_nonneg _ _)) (by norm_num)
  · simp_rw [E1]
    exact int_mean r b n t _ cs
  · simp_rw [E2]
    exact int_mean r b n t _ (cr r b n hg)
  · simp_rw [E3]
    exact int_mean r b n t _ (cp r b n hg)
  · simp_rw [E1,E2]
    rw [←sum_mean r b n t _ cs,←sum_mean r b n t _ (cr r b n hg)]
    exact total r b n t eq
  · simp_rw [E3]
    exact sum_mean r b n t _ (cp r b n hg)

#print axioms cg
#print axioms ch
#print axioms total
#print axioms of_bo
end WinterIntegral
end
end

/- Source file Formal/Lean/WinterBoxFiber.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterGreen
set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

def cell (n : ℕ) (R : ℝ) : Set (Fin n → ℝ) := univ.pi (fun _ => Icc (-R) R)

theorem cell_compact (n : ℕ) (R : ℝ) : IsCompact (cell n R) :=
  isCompact_univ_pi (fun _ => isCompact_Icc)

/-- A zero integral on every coordinate line gives zero on the whole box. -/
theorem fibre_zero {n : ℕ} (k : Fin n) (R : ℝ) (F : (Fin n → ℝ) → ℝ)
    (hi : IntegrableOn F (cell n R))
    (hf : ∀ y, (∫ t in Icc (-R) R, F (Function.update y k t)) = 0) :
    (∫ y in cell n R, F y) = 0 := by
  cases n with
  | zero => exact Fin.elim0 k
  | succ n =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) k).symm
    let ν : Measure ℝ := volume.restrict (Icc (-R) R)
    have m : MeasurePreserving e (ν.prod (Measure.pi (fun _ : Fin n => ν)))
        (volume.restrict (cell (n+1) R)) := by
      rw [cell, volume_pi, Measure.restrict_pi_pi]
      exact (measurePreserving_piFinSuccAbove (fun _ => ν) k).symm
    have e_eq (y : Fin n → ℝ) (t : ℝ) :
        e (t,y) = Function.update (e (0,y)) k t := by
      apply e.symm.injective
      rw [MeasurableEquiv.symm_apply_apply]
      apply Prod.ext
      · change t = Function.update (e (0,y)) k t k
        rw [Function.update_self]
      funext i
      change y i = Function.update (e (0,y)) k t (k.succAbove i)
      rw [Function.update_of_ne (k.succAbove_ne i)]
      exact congrArg (fun w => w.2 i) (e.symm_apply_apply (0,y)).symm
    rw [← m.integral_comp e.measurableEmbedding F,
      integral_prod_symm (fun w => F (e w)) ((m.integrable_comp_emb e.measurableEmbedding).mpr hi)]
    have hz (y : Fin n → ℝ) : (∫ t, F (e (t,y)) ∂ν) = 0 := by
      apply Eq.trans _ (hf (e (0,y)))
      exact integral_congr_ae (ae_of_all _ fun t => congrArg F (e_eq y t))
    simp only [hz,integral_zero]

#print axioms fibre_zero

end WinterGreen
end
end

/- Source file Formal/Lean/WinterBoxCoords.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterGreen
set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

def liftCoords (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (y : Fin (Module.finrank ℝ W) → ℝ) :=
  (stdOrthonormalBasis ℝ W).repr.symm (WithLp.toLp 2 y)

theorem coords_preserving (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] :
    MeasurePreserving (liftCoords W) volume volume :=
  (stdOrthonormalBasis ℝ W).repr.symm.measurePreserving.comp
    (PiLp.volume_preserving_toLp (Fin (Module.finrank ℝ W)))

theorem coords_embedding (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W] :
    MeasurableEmbedding (liftCoords W) :=
  (stdOrthonormalBasis ℝ W).repr.symm.toMeasurableEquiv.measurableEmbedding.comp
    (MeasurableEquiv.toLp 2 (Fin (Module.finrank ℝ W) → ℝ)).measurableEmbedding

section
omit [MeasurableSpace W] [BorelSpace W]
variable (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

theorem coords_cont : Continuous (liftCoords W) :=
  (stdOrthonormalBasis ℝ W).repr.symm.continuous.comp (PiLp.continuous_toLp _ _)

theorem read_coord (y : Fin (Module.finrank ℝ W) → ℝ) (i : Fin (Module.finrank ℝ W)) :
    ⟪stdOrthonormalBasis ℝ W i,liftCoords W y⟫ = y i := by
  rw [← OrthonormalBasis.repr_apply_apply, liftCoords,
    LinearIsometryEquiv.apply_symm_apply]

theorem coords_preimage (t : ℕ) :
    liftCoords W ⁻¹' box W t = cell (Module.finrank ℝ W) (t+1) := by
  ext y
  simp only [mem_preimage,box,mem_ofPred_eq,cell,Set.mem_pi,mem_univ,true_implies,
    abs_le,read_coord,mem_Icc]

theorem compact (t : ℕ) : IsCompact (box W t) := by
  have sur : Function.Surjective (liftCoords W) := by
    intro x
    refine ⟨((stdOrthonormalBasis ℝ W).repr x).ofLp,?_⟩
    rw [liftCoords,WithLp.toLp_ofLp,LinearIsometryEquiv.symm_apply_apply]
  rw [← Set.image_preimage_eq (box W t) sur,coords_preimage]
  exact (cell_compact _ _).image (coords_cont W)

theorem coords_line (y : Fin (Module.finrank ℝ W) → ℝ) (k : Fin (Module.finrank ℝ W))
    (t : ℝ) :
    liftCoords W (Function.update y k t) =
      liftCoords W (Function.update y k 0) + t • stdOrthonormalBasis ℝ W k := by
  apply (stdOrthonormalBasis ℝ W).repr.injective
  rw [map_add,map_smul, OrthonormalBasis.repr_self, liftCoords,liftCoords,
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  ext i
  by_cases h : i = k
  · subst i; simp
  simp [h]

end

#print axioms compact
#print axioms coords_line
#print axioms coords_preserving

end WinterGreen
end
end

/- Source file Formal/Lean/WinterGreen.lean -/
section
open MeasureTheory Set Filter Topology WinterBridge
open scoped RealInnerProductSpace
noncomputable section
namespace WinterGreen
set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]

local notation "I" => Fin (Module.finrank ℝ W)

theorem direction_zero (t : ℕ) (k : I) (f : W → ℝ) (hf : ContDiff ℝ 1 f)
    (zero : ∀ x, |⟪stdOrthonormalBasis ℝ W k,x⟫| = (t:ℝ)+1 → f x = 0) :
    (∫ x in box W t, d k f x) = 0 := by
  rw [← (coords_preserving W).setIntegral_preimage_emb (coords_embedding W),coords_preimage]
  apply fibre_zero k
  · exact ((d_cont k hf).comp (coords_cont W)).continuousOn.integrableOn_compact
      (cell_compact _ _)
  intro y
  let R := (t:ℝ)+1
  let L (s : ℝ) := liftCoords W (Function.update y k s)
  have hl (s : ℝ) : HasDerivAt L (stdOrthonormalBasis ℝ W k) s := by
    have e : L = (fun q => liftCoords W (Function.update y k 0) +
        q • stdOrthonormalBasis ℝ W k) := funext (coords_line W y k)
    rw [e]
    simpa using (((hasDerivAt_id' s).smul_const (stdOrthonormalBasis ℝ W k)).const_add
        (liftCoords W (Function.update y k 0)))
  have dh (s : ℝ) : HasDerivAt (f ∘ L) (d k f (L s)) s :=
    (hf.differentiable one_ne_zero (L s)).hasFDerivAt.comp_hasDerivAt s (hl s)
  have cl : Continuous L := continuous_iff_continuousAt.mpr fun s => (hl s).continuousAt
  have int : IntervalIntegrable (fun s => d k f (L s)) volume (-R) R :=
    ((d_cont k hf).comp cl).intervalIntegrable _ _
  have endpoints (s : ℝ) (hs : |s| = R) : (f ∘ L) s = 0 := by
    apply zero
    simpa only [L,read_coord,Function.update_self] using hs
  have hR : 0 ≤ R := by unfold R; positivity
  change (∫ s in Icc (-R) R, d k f (L s)) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self hR),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => dh s) int,
    endpoints R (abs_of_nonneg hR), endpoints (-R) (by rw [abs_neg,abs_of_nonneg hR]),
    sub_zero]

omit [MeasurableSpace W] [BorelSpace W] in
theorem d_mul (k : I) {f g : W → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (x : W) :
    d k (fun y => f y * g y) x = d k f x * g x + f x * d k g x := by
  have hd := ((hf.differentiable one_ne_zero x).hasFDerivAt.fun_mul
    (hg.differentiable one_ne_zero x).hasFDerivAt).fderiv
  unfold d
  rw [hd]
  simp only [add_apply,smul_apply,smul_eq_mul]
  ring

/-- Coordinate Green identity. Either factor may provide the zero trace. -/
theorem green_dir (t : ℕ) (k : I) (f g : W → ℝ)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (zero : ∀ x, |⟪stdOrthonormalBasis ℝ W k,x⟫| = (t:ℝ)+1 → f x * g x = 0) :
    (∫ x in box W t, d k f x * g x) = -(∫ x in box W t, f x * d k g x) := by
  have e := direction_zero t k (fun y => f y * g y) (hf.mul hg) zero
  have h₁ : IntegrableOn (fun x => d k f x * g x) (box W t) :=
    ((d_cont k hf).mul hg.continuous).continuousOn.integrableOn_compact (compact W t)
  have h₂ : IntegrableOn (fun x => f x * d k g x) (box W t) :=
    (hf.continuous.mul (d_cont k hg)).continuousOn.integrableOn_compact (compact W t)
  simp_rw [d_mul k hf hg] at e
  rw [integral_add h₁ h₂] at e
  exact eq_neg_of_add_eq_zero_left e

#print axioms direction_zero
#print axioms green_dir

end WinterGreen
end
end

/- Source file Formal/Lean/WinterCommutation.lean -/
section

/-!
Commutator of the weighted positive Laplacian with a coordinate
derivative. Schwarz symmetry is applied twice on the test and once
on each of its first derivatives. All formulas hold on the ambient space.
-/
open MeasureTheory WinterBridge WinterGreen
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBochner
set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {u v V : W → ℝ}
local notation "I" => Fin (Module.finrank ℝ W)

def part (V u : W → ℝ) (i : I) (x : W) := d i V x * d i u x - d i (d i u) x
def L (V u : W → ℝ) (x : W) := ∑ i, part V u i x
def sandwich (V u : W → ℝ) (x : W) :=
  fderiv ℝ (fun y => fderiv ℝ V y (grad u x)) x (grad u x)

lemma L_eq (V u : W → ℝ) (x : W) :
    L V u x = negLap u x + fderiv ℝ V x (grad u x) := by
  rw [L,grad_apply,negLap,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold part d
  ring

lemma part_cont (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u) (i : I) :
    Continuous (part V u i) :=
  ((d_cont i hV).mul (d_cont i (hu.of_le (by norm_num)))).sub (d_cont i (d_C1 i hu))

lemma part_C1 (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 3 u) (i : I) :
    ContDiff ℝ 1 (part V u i) :=
  ((d_C1 i hV).mul (d_C1 i (hu.of_le (by norm_num)))).sub (d_C1 i (d_C2 i hu))

lemma L_C1 (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 3 u) :
    ContDiff ℝ 1 (L V u) :=
  ContDiff.sum fun i _ => part_C1 hV hu i

omit [FiniteDimensional ℝ W] in
lemma second (hu : ContDiff ℝ 2 u) (x a b : W) :
    fderiv ℝ (fun y => fderiv ℝ u y a) x b = fderiv ℝ (fderiv ℝ u) x b a := by
  have H := ((hu.fderiv_right (by norm_num : (1:WithTop ℕ∞) + 1 ≤ 2)).differentiable
    one_ne_zero x).hasFDerivAt.clm_apply (hasFDerivAt_const a x)
  rw [H.fderiv]
  simp

lemma commute (hu : ContDiff ℝ 2 u) (k l : I) : d k (d l u) = d l (d k u) := by
  funext x
  unfold d
  rw [second hu,second hu]
  exact hu.contDiffAt.isSymmSndFDerivAt (by simp) _ _

lemma Wall.second {t : ℕ} (a : Wall t u) (hu : ContDiff ℝ 2 u) (i j : I)
    (x : W) (hx : |⟪stdOrthonormalBasis ℝ W i,x⟫| = (t:ℝ)+1) :
    d i (d j u) x * d j u x = 0 := by
  by_cases ij : i = j
  · subst j
    rw [a i x hx, mul_zero]
  · rw [commute hu, a.tangent hu ij x hx, zero_mul]

lemma d_part (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 3 u) (i j : I) (x : W) :
    d j (part V u i) x =
      part V (d j u) i x + d i u x * d j (d i V) x := by
  have u2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  unfold part
  rw [d_sub j ((d_C1 i hV).mul (d_C1 i u2)) (d_C1 i (d_C2 i hu))]
  dsimp only
  rw [d_mul j (d_C1 i hV) (d_C1 i u2),commute (d_C2 i hu) j i,commute u2 j i]
  ring

lemma d_L (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 3 u) (j : I) (x : W) :
    d j (L V u) x =
      L V (d j u) x + ∑ i, d i u x * d j (d i V) x := by
  have D := HasFDerivAt.fun_sum (u:=Finset.univ) (A:=part V u)
    (A':=fun i => fderiv ℝ (part V u i) x)
    (fun i _ => ((part_C1 hV hu i).differentiable one_ne_zero x).hasFDerivAt)
  change fderiv ℝ (fun y => ∑ i, part V u i y) x _ = _
  rw [D.fderiv,sum_apply,L,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => d_part hV hu i j x

lemma sandwich_eq (hV : ContDiff ℝ 2 V) (u : W → ℝ) (x : W) :
    sandwich V u x = ∑ j, d j u x * ∑ i, d i u x * d j (d i V) x := by
  rw [sandwich,second hV]
  let T := fderiv ℝ (fderiv ℝ V) x
  change T (grad u x) (grad u x) = _
  have E : T (grad u x) = ∑ j, d j u x • T (stdOrthonormalBasis ℝ W j) := by
    rw [← grad_basis,map_sum]
    exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _
  rw [E,sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_apply,smul_eq_mul,grad_apply]
  unfold T d
  simp only [second hV]

lemma commutator (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 3 u) (x : W) :
    (∑ j, d j u x * d j (L V u) x) =
      (∑ j, L V (d j u) x * d j u x) + sandwich V u x := by
  rw [sandwich_eq hV,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [d_L hV hu]
  ring

#print axioms second
#print axioms commute
#print axioms Wall.second
#print axioms d_L
#print axioms sandwich_eq
#print axioms commutator
end WinterBochner
end
end

/- Source file Formal/Lean/WinterWeightedGreen.lean -/
section

/-!
Weighted Green identity from the unweighted coordinate identity.
The vanishing boundary product permits both applications needed for
Bochner. The second application uses tangential differentiation.
-/
open MeasureTheory WinterBridge WinterGreen
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBochner
set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {u v V : W → ℝ}
local notation "I" => Fin (Module.finrank ℝ W)

lemma L_cont (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u) :
    Continuous (L V u) :=
  continuous_finsetSum _ fun i _ => part_cont hV hu i

lemma sandwich_cont (hV : ContDiff ℝ 2 V) (hu : ContDiff ℝ 1 u) :
    Continuous (sandwich V u) := by
  rw [show sandwich V u =
    fun x => ∑ j, d j u x * ∑ i, d i u x * d j (d i V) x from funext (sandwich_eq hV u)]
  exact continuous_finsetSum _ fun j _ => (d_cont j hu).mul <|
    continuous_finsetSum _ fun i _ => (d_cont i hu).mul (d_cont j (d_C1 i hV))

lemma flux (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u) (k : I) (x : W) :
    d k (fun y => d k u y * Real.exp (-V y)) x = -(part V u k x * Real.exp (-V x)) := by
  have E : d k (fun y => Real.exp (-V y)) x = Real.exp (-V x) * (-d k V x) := by
    unfold d
    rw [((hV.differentiable one_ne_zero x).hasFDerivAt.fun_neg.exp).fderiv]
    simp
  rw [d_mul k (d_C1 k hu) hV.neg.exp,E,part]
  ring

lemma grad_dot (u v : W → ℝ) (x : W) :
    ⟪grad u x,grad v x⟫ = ∑ k, d k u x * d k v x := by
  rw [real_inner_comm,grad_inner,grad_apply]
  rfl
#print axioms grad_dot
#print axioms flux

variable [MeasurableSpace W] [BorelSpace W]

lemma green_part (t : ℕ) (k : I) (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 1 v)
    (zero : ∀ x, |⟪stdOrthonormalBasis ℝ W k,x⟫| = (t:ℝ)+1 → d k u x * v x = 0) :
    (∫ x in box W t, part V u k x * v x * Real.exp (-V x)) =
      ∫ x in box W t, d k u x * d k v x * Real.exp (-V x) := by
  have z : ∀ x, |⟪stdOrthonormalBasis ℝ W k,x⟫| = (t:ℝ)+1 →
      d k u x * Real.exp (-V x) * v x = 0 := by
    intro x hx
    rw [mul_right_comm,zero x hx,zero_mul]
  have h := green_dir t k (fun x => d k u x * Real.exp (-V x)) v
    ((d_C1 k hu).mul hV.neg.exp) hv z
  have eq (x : W) : d k (fun y => d k u y * Real.exp (-V y)) x * v x =
      -(part V u k x * v x * Real.exp (-V x)) := by
    rw [flux hV hu]
    ring
  simp_rw [eq,integral_neg,show ∀ x, d k u x * Real.exp (-V x) * d k v x =
    d k u x * d k v x * Real.exp (-V x) from fun _ => mul_right_comm _ _ _] at h
  exact neg_injective h

lemma green_sum (t : ℕ) (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 1 v)
    (zero : ∀ (k : I) (x : W), |⟪stdOrthonormalBasis ℝ W k,x⟫| = (t:ℝ)+1 →
      d k u x * v x = 0) :
    (∫ x in box W t, L V u x * v x * Real.exp (-V x)) =
      ∫ x in box W t, (∑ k, d k u x * d k v x) * Real.exp (-V x) := by
  have eu : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have f (i : I) : IntegrableOn
      (fun x => part V u i x * v x * Real.exp (-V x)) (box W t) :=
    (((part_cont hV hu i).mul hv.continuous).mul hV.continuous.neg.rexp).continuousOn
      |>.integrableOn_compact (compact W t)
  have g (i : I) : IntegrableOn
      (fun x => d i u x * d i v x * Real.exp (-V x)) (box W t) :=
    (((d_cont i eu).mul (d_cont i hv)).mul hV.continuous.neg.rexp).continuousOn
      |>.integrableOn_compact (compact W t)
  simp only [L,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => f i), integral_finsetSum _ (fun i _ => g i)]
  exact Finset.sum_congr rfl fun i _ => green_part t i hV hu hv (zero i)

theorem green (t : ℕ) (V u v : W → ℝ) (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 1 v) (wall : Wall t u) :
    (∫ x in box W t, (negLap u x + fderiv ℝ V x (grad u x)) * v x * Real.exp (-V x)) =
      ∫ x in box W t, ⟪grad u x,grad v x⟫ * Real.exp (-V x) := by
  simp_rw [← L_eq,grad_dot]
  exact green_sum t hV hu hv fun i x hx => by rw [wall i x hx,zero_mul]

#print axioms green_part
#print axioms green_sum
#print axioms green
end WinterBochner
end
end

/- Source file Formal/Lean/WinterBochner.lean -/
section

/-!
Scalar Bochner identity on actual finite-dimensional cubes. The
coordinate formula for compact boxes is used twice, once against
the full operator and once on each component of the gradient.
-/
open MeasureTheory WinterBridge WinterGreen
open scoped RealInnerProductSpace
noncomputable section
namespace WinterBochner
set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
local notation "I" => Fin (Module.finrank ℝ W)

def contraction (V u : W → ℝ) (x : W) := ∑ j, L V (d j u) x * d j u x

omit [MeasurableSpace W] [BorelSpace W] in
lemma contraction_cont {V u : W → ℝ} (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 3 u) :
    Continuous (contraction V u) :=
  continuous_finsetSum _ fun i _ =>
    (L_cont hV (d_C2 i hu)).mul (d_cont i (hu.of_le (by norm_num)))

lemma green_hess (t : ℕ) {V u : W → ℝ} (hV : ContDiff ℝ 1 V) (hu : ContDiff ℝ 3 u)
    (wall : Wall t u) :
    (∫ x in box W t, contraction V u x * Real.exp (-V x)) =
      ∫ x in box W t, hessSq u x * Real.exp (-V x) := by
  have u2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have f (i : I) : IntegrableOn
      (fun x => L V (d i u) x * d i u x * Real.exp (-V x)) (box W t) :=
    (((L_cont hV (d_C2 i hu)).mul (d_C1 i u2).continuous).mul hV.continuous.neg.rexp)
      |>.continuousOn.integrableOn_compact (compact W t)
  have g (i : I) : IntegrableOn
      (fun x => (∑ j, (d j (d i u) x)^2) * Real.exp (-V x)) (box W t) :=
    ((continuous_finsetSum _ fun j _ => (d_cont j (d_C1 i u2)).pow 2).mul
      hV.continuous.neg.rexp).continuousOn.integrableOn_compact (compact W t)
  unfold contraction hessSq
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => f i)]
  have g' (i : I) : IntegrableOn
      (fun x => ∑ j, (d j (d i u) x)^2 * Real.exp (-V x)) (box W t) := by
    simpa only [Finset.sum_mul] using g i
  rw [integral_finsetSum _ (fun i _ => g' i)]
  apply Finset.sum_congr rfl
  intro i _
  have E := green_sum t hV (d_C2 i hu) (d_C1 i u2) (fun j => wall.second u2 j i)
  simpa only [Finset.sum_mul,pow_two] using E

theorem bochner (t : ℕ) (V u : W → ℝ) (hv : ContDiff ℝ 2 V)
    (hu : ContDiff ℝ 3 u) (wall : Wall t u) :
    (∫ x in box W t, (negLap u x + fderiv ℝ V x (grad u x))^2 * Real.exp (-V x)) =
      ∫ x in box W t, (hessSq u x +
        fderiv ℝ (fun y => fderiv ℝ V y (grad u x)) x (grad u x)) * Real.exp (-V x) := by
  have u2 : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  have u1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have v1 : ContDiff ℝ 1 V := hv.of_le (by norm_num)
  have i₁ : IntegrableOn (fun x => contraction V u x * Real.exp (-V x)) (box W t) :=
    ((contraction_cont v1 hu).mul hv.continuous.neg.rexp).continuousOn.integrableOn_compact
      (compact W t)
  have i₂ : IntegrableOn (fun x => sandwich V u x * Real.exp (-V x)) (box W t) :=
    ((sandwich_cont hv u1).mul hv.continuous.neg.rexp).continuousOn.integrableOn_compact
      (compact W t)
  have i₃ : IntegrableOn (fun x => hessSq u x * Real.exp (-V x)) (box W t) :=
    ((hessSq_cont u2).mul hv.continuous.neg.rexp).continuousOn.integrableOn_compact
      (compact W t)
  have a := green_sum t v1 u2 (L_C1 hv hu) (fun k x hx => by rw [wall k x hx,zero_mul])
  change _ = ∫ x in box W t, (hessSq u x + sandwich V u x) * Real.exp (-V x)
  simp_rw [← L_eq,pow_two]
  rw [a]
  have C (x : W) : (∑ j, d j u x * d j (L V u) x) =
      contraction V u x + sandwich V u x := commutator hv hu x
  simp_rw [C,add_mul]
  rw [integral_add i₁ i₂,integral_add i₃ i₂,green_hess t v1 hu wall]
#print axioms green_hess
#print axioms bochner
end WinterBochner
end
end

/- Source file Formal/Lean/WinterCubeBochner.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterBridge WinterWedge WinterCurtain
  WinterTriangle WinterVolume WinterHilbert
open scoped RealInnerProductSpace
noncomputable section
namespace WinterIntegral
open WinterBochner
set_option maxHeartbeats 1500000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable (r : V → W) (b : V → ℝ) (n t : ℕ)
variable (g : V → W → ℝ)
    (hg : ∀ i, ContDiff ℝ 3 (g i)) (wall : ∀ i, Wall t (g i))
include hg wall

theorem pair_formula (i j : V) :
    (∫ x in box W t, pairT r b n g i j x ∂ν r b i j n) =
      (∫ x in box W t, pairG g i j x ∂ν r b i j n) +
      (∫ x in box W t, pairH g i j x ∂ν r b i j n) +
       ∫ x in box W t, pairR r b n g i j x ∂ν r b i j n := by
  let f := fun y => g i y - g j y
  let pot := potential r b n i j
  have two (k : V) : ContDiff ℝ 2 (g k) := (hg k).of_le (by norm_num)
  have one (k : V) : ContDiff ℝ 1 (g k) := (hg k).of_le (by norm_num)
  have bd : Wall t f := (wall i).sub (wall j) (one i) (one j)
  have eq := bochner t pot f (smooth r b n i j) ((hg i).sub (hg j)) bd
  have et (x) : pairT r b n g i j x =
      (negLap f x + fderiv ℝ pot x (grad f x))^2 := by
    unfold f
    rw [negLap_sub (two i) (two j),grad_sub (one i) (one j)]
    rfl
  have er (x) : pairG g i j x + pairH g i j x + pairR r b n g i j x =
      hessSq f x + fderiv ℝ (fun y => fderiv ℝ pot y (grad f x)) x (grad f x) := by
    unfold f pairG pairH velocities pairR WinterCurtain.residual pot
    rw [grad_sub (one i) (one j)]
    unfold velocities
    ring
  have ig := pair_int r b n t _ (cg two) i j
  have ih := pair_int r b n t _ (ch two) i j
  have ir := pair_int r b n t _ (cr r b n two) i j
  have igH : IntegrableOn (fun x => pairG g i j x + pairH g i j x) (box W t)
      (ν r b i j n) := ig.add ih
  rw [←integral_add ig ih,←integral_add igH ir,volume_integral,volume_integral]
  simp_rw [et,er]
  exact congrArg (coeff W n * ·) eq

def physical : Scalar V W (avg r b n t (pairG g)) (avg r b n t (pairP r b n g)) :=
  of_bo r b n t g (fun i => (hg i).of_le (by norm_num)) (pair_formula r b n t g hg wall)

theorem coercive :
    avg r b n t (pairG g) + avg r b n t (pairH g) ≤ avg r b n t (pairP r b n g) :=
  gain (physical r b n t g hg wall)

#print axioms pair_formula
#print axioms physical
#print axioms coercive
end WinterIntegral
end
end

/- Source file Formal/Lean/WinterCubeGreen.lean -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology WinterBridge WinterWedge WinterCurtain
  WinterTriangle WinterVolume WinterHilbert
open scoped RealInnerProductSpace
noncomputable section
namespace WinterIntegral
open WinterBochner
set_option maxHeartbeats 1500000
variable {V W : Type} [Fintype V] [Nonempty V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
variable (r : V → W) (b : V → ℝ) (n t : ℕ)
variable (g f : V → W → ℝ)
def testT (i j : V) (x : W) :=
  operator r b n x (velocities g x) (laps g x) i j * (f i x - f j x)
def testP (i j : V) (x : W) := (rowT r b n g x i - rowT r b n g x j) * (f i x - f j x)
def testG (i j : V) (x : W) :=
  ⟪velocities g x i - velocities g x j,velocities f x i - velocities f x j⟫

omit [MeasurableSpace W] [BorelSpace W] in
theorem orth (x : W) : meanAt r b n (testT r b n g f) x = meanAt r b n (testP r b n g f) x := by
  let v := common r b n x (velocities g x) (laps g x)
  let Y := table r n (velocities g x)
  have he := centered (sum_p r b n x) Y
  have hz : ∀ i j, skew (cent (p r b n x) Y) i j = -skew (cent (p r b n x) Y) j i :=
    fun _ _ => (neg_sub _ _).symm
  have hr : ∀ i j, step v Y i j = -step v Y j i := by intros; unfold step;ring
  have eq := cycle_decomposition (sum_p r b n x) hr hz he (circulation _ _ _)
  have orth := orthogonal _ (fun i => f i x) hz he
  unfold meanAt testT testP rowT
  simp_rw [operator_eq]
  refine congrArg (· / 2) (sub_eq_zero.mp ?_)
  rw [← orth,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change p r b n x i * p r b n x j * (step v Y i j * (f i x - f j x)) -
    p r b n x i * p r b n x j * (proj (p r b n x) (step v Y) i j * (f i x - f j x)) = _
  rw [eq i j]
  ring

variable (hg : ∀ i, ContDiff ℝ 2 (g i)) (hf : ∀ i, ContDiff ℝ 1 (f i))
  (wall : ∀ i, Wall t (g i))
include hg hf wall
theorem green_pair (i j : V) :
    (∫ x in box W t, testT r b n g f i j x ∂ν r b i j n) =
    ∫ x in box W t, testG g f i j x ∂ν r b i j n := by
  have one (k) : ContDiff ℝ 1 (g k) := (hg k).of_le (by norm_num)
  have bd := (wall i).sub (wall j) (one i) (one j)
  have eq := green t (potential r b n i j) (fun y => g i y - g j y) (fun y => f i y - f j y)
    ((smooth r b n i j).of_le (by norm_num)) ((hg i).sub (hg j)) ((hf i).sub (hf j)) bd
  rw [volume_integral,volume_integral]
  simp_rw [grad_sub (one i) (one j),grad_sub (hf i) (hf j),negLap_sub (hg i) (hg j)] at eq
  exact congrArg (coeff W n * ·) eq

theorem green_avg : avg r b n t (testP r b n g f) = avg r b n t (testG g f) := by
  have cf (i j : V) := (hf i).continuous.sub (hf j).continuous
  have ct (i) : Continuous (fun x => rowT r b n g x i) :=
    continuous_finsetSum _ fun k _ => (p_smooth _ _ _ _).continuous.mul (co r b n hg i k)
  have hP (i j) : Continuous (testP r b n g f i j) := ((ct i).sub (ct j)).mul (cf i j)
  have hT (i j) : Continuous (testT r b n g f i j) := (co r b n hg i j).mul (cf i j)
  calc
    _ = avg r b n t (testT r b n g f) := by
      rw [sum_mean _ _ _ _ _ hT,sum_mean _ _ _ _ _ hP]
      simp_rw [orth]
    _ = _ := by simp only [avg,green_pair r b n t g f hg hf wall]

#print axioms orth
#print axioms green_pair
#print axioms green_avg
end WinterIntegral
end
end

/- Source file Formal/Lean/WinterVertices.lean -/
section
open Set MeasureTheory Filter Topology Submodule WinterCells WinterRadial
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 850000
variable {W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {P : V → W} {i j k : V}

/-- Every point is a genuine exposed vertex of the convex hull. -/
def Vertices (P : V → W) :=
  ∀ i, ∃ x : W, ∀ j, j ≠ i → ⟪P j,x⟫ < ⟪P i,x⟫

theorem Vertices.inj (h : Vertices P) : Function.Injective P := by
  intro i j e
  by_contra n
  obtain ⟨x,hx⟩ := h j
  exact (hx i n).ne (by rw [e])

theorem Vertices.transverse (h : Vertices P) (ij : i ≠ j) (ki : k ≠ i) (kj : k ≠ j) :
    P k - P i ∉ ℝ ∙ (P j-P i) := by
  intro he
  obtain ⟨t,tv⟩ := mem_span_singleton.mp he
  have eq (z : W) : t*(⟪P j,z⟫-⟪P i,z⟫) = ⟪P k,z⟫-⟪P i,z⟫ := by
    rw [←inner_sub_left, ←inner_sub_left, ←real_inner_smul_left, tv]
  obtain ⟨x,hx⟩ := h i
  obtain ⟨y,hy⟩ := h j
  obtain ⟨z,hz⟩ := h k
  have tp : 0 < t := by
    by_contra! hle
    linarith [mul_nonneg_of_nonpos_of_nonpos hle (sub_nonpos.mpr (hx j ij.symm).le),
      eq x, hx k ki]
  have lt : t < 1 := by
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (hy i ij).le),
      eq y,hy k kj]
  have hp : 0 < ⟪P j,z⟫ - ⟪P i,z⟫ := by
    by_contra! hle
    linarith [mul_nonpos_of_nonneg_of_nonpos tp.le hle,eq z,hz i ki.symm]
  linarith [mul_lt_mul_of_pos_right lt hp,eq z,hz j kj.symm]

variable [Fintype V]

theorem Vertices.generic (h : Vertices P) (ij : i ≠ j)
    (A : Plane W →ₗᵢ[ℝ] W)
    (ran : ∀ x : W, (∃ y, A y = x) ↔ ⟪P j-P i,x⟫ = 0) :
    ∀ᵐ u : Plane W ∂volume, ∀ k, k ≠ i → k ≠ j → ⟪P k-P i,A u⟫ ≠ 0 := by
  apply ae_all_iff.mpr
  intro k
  by_cases ki : k = i
  · simp [ki]
  by_cases kj : k = j
  · simp [kj]
  simp only [ki,kj,ne_eq,not_false_eq_true,true_implies]
  let S := LinearMap.ker ((innerₗ W (P k-P i)).comp A.toLinearMap)
  have vn := h.inj.ne ij.symm
  have un := sub_ne_zero.mpr vn
  let v := conormal (P j-P i) (P k-P i)
  have ne : S ≠ ⊤ := by
    intro ht
    obtain ⟨u,eu⟩ := (ran v).mpr (by rw [real_inner_comm];exact normal_orth un)
    have hu : u ∈ S := ht.symm ▸ (Submodule.mem_top : u ∈ (⊤ : Submodule ℝ (Plane W)))
    have no : ⟪P k-P i,A u⟫ = 0 := hu
    rw [eu,real_inner_comm,normal_eval un] at no
    exact (sq_pos_of_pos (norm_pos_iff.mpr (normal_pos (h.transverse ij ki kj)))).ne' no
  rw [ae_iff]
  simp only [not_not]
  exact Measure.addHaar_submodule (volume : Measure (Plane W)) S ne

#print axioms Vertices.generic
#print axioms Vertices.transverse
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterFrames.lean -/
section
open Set MeasureTheory Filter Topology Submodule WinterCells WinterRadial
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 850000
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {i : Type} {l : Filter i} {x : i → W} {v : W}

omit [FiniteDimensional ℝ W] in
theorem orth_scale {u y : W} (hu : u ≠ 0) :
    ⟪‖u‖⁻¹ • u,y⟫ = 0 ↔ ⟪u,y⟫ = 0 := by
  rw [real_inner_smul_left,mul_eq_zero]
  exact or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hu))

omit [FiniteDimensional ℝ W] in
theorem unit {u : W} (hu : u ≠ 0) : ‖‖u‖⁻¹ • u‖ = 1 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]

def mirror (v w : W) := (ℝ ∙ (‖v‖⁻¹ • v - -(‖w‖⁻¹ • w)))ᗮ.reflection

omit [FiniteDimensional ℝ W] in
theorem mirror_orth {w : W} (hv : v ≠ 0) (hw : w ≠ 0) (y : W) :
    ⟪w,mirror v w y⟫ = 0 ↔ ⟪v,y⟫ = 0 := by
  have he : mirror v w (‖v‖⁻¹ • v) = -(‖w‖⁻¹ • w) :=
    reflection_sub ((unit hv).trans ((norm_neg _).trans (unit hw)).symm)
  rw [←orth_scale hw, ←orth_scale hv, ←(mirror v w).inner_map_map (‖v‖⁻¹ • v) y,
    he,inner_neg_left,neg_eq_zero]

omit [FiniteDimensional ℝ W] in
theorem mirror_lim (hv : v ≠ 0) (hx : Tendsto x l (𝓝 v))
    {y : W} (hy : ⟪v,y⟫ = 0) : Tendsto (fun s => mirror v (x s) y) l (𝓝 y) := by
  let z := ‖v‖⁻¹ • v
  let k := fun s => z - -(‖x s‖⁻¹ • x s)
  have kt : Tendsto k l (𝓝 (z - -z)) := tendsto_const_nhds.sub
    (((hx.norm.inv₀ (norm_ne_zero_iff.mpr hv)).smul hx).neg)
  have hn : z - -z ≠ 0 := by
    rw [sub_neg_eq_add,←two_smul ℝ]
    exact smul_ne_zero two_ne_zero (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv)) hv)
  have hz : ⟪z - -z,y⟫ = 0 := by
    rw [inner_sub_left,inner_neg_left,show ⟪z,y⟫ = 0 from (orth_scale hv).mpr hy]
    simp
  have ht := (((kt.inner tendsto_const_nhds (𝕜 := ℝ) (y := y)).div (kt.norm.pow 2)
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).smul kt)
  have h : Tendsto (fun s => -(2 • ((⟪k s,y⟫/‖k s‖^2) • k s) - y)) l (𝓝 y) := by
    simpa only [Pi.div_apply,hz,zero_div,zero_smul,smul_zero,zero_sub,neg_neg] using ((ht.const_smul (2:ℕ)).sub (tendsto_const_nhds (x:=y))).neg
  refine h.congr' ?_
  filter_upwards with s
  ·
    unfold mirror k z
    rw [reflection_orthogonal_apply, reflection_singleton_apply,RCLike.ofReal_real_eq_id, id_eq]
#print axioms mirror_lim
#print axioms mirror_orth
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterEndpointPatch.lean -/
section
open Set MeasureTheory Filter Topology Submodule WinterCells WinterRadial
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1400000
variable {W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype V]
  {P : V → W} {i j : V} {r : ℝ → V → W} {b : ℝ → V → ℝ}
  {l : Filter ℝ}

theorem eventually_pair (rt : ∀ k, Tendsto (fun t => r t k) l (𝓝 (P k)))
    (bt : ∀ k, Tendsto (fun t => b t k - b t i) l (𝓝 0))
    {x : ℝ → W} {y : W} (xt : Tendsto x l (𝓝 y))
    (eq : ∀ᶠ t in l, ⟪r t i,x t⟫ + b t i = ⟪r t j,x t⟫ + b t j)
    (tie : ⟪P j-P i,y⟫ = 0)
    (reg : ∀ k, k ≠ i → k ≠ j → ⟪P k-P i,y⟫ ≠ 0) :
    ∀ᶠ t in l, strictPair (r t) (b t) i j (x t) ↔ strictPair P 0 i j y := by
  have cmp : ∀ᶠ t in l, ∀ k, k ≠ i → k ≠ j →
      (⟪r t k,x t⟫ + b t k < ⟪r t i,x t⟫ + b t i ↔ ⟪P k,y⟫ < ⟪P i,y⟫) := by
    apply eventually_all.mpr
    intro k
    by_cases ki : k = i
    · simp [ki]
    by_cases kj : k = j
    · simp [kj]
    have a : Tendsto (fun t => ⟪r t k,x t⟫ + (b t k-b t i)) l (𝓝 ⟪P k,y⟫) := by
      simpa only [add_zero] using (((rt k).inner xt (𝕜 := ℝ)).add (bt k))
    have z := (rt i).inner xt (𝕜 := ℝ)
    have ne := reg k ki kj
    rw [inner_sub_left,sub_ne_zero] at ne
    rcases ne.lt_or_gt with lo | hi
    · filter_upwards [a.eventually_lt z lo] with t ht _ _
      exact iff_of_true (by linarith) lo
    · filter_upwards [z.eventually_lt a hi] with t ht _ _
      exact iff_of_false (by linarith) (not_lt.mpr hi.le)
  filter_upwards [eq,cmp] with t ht h
  rw [inner_sub_left,sub_eq_zero] at tie
  exact ⟨fun d => ⟨by simpa using tie.symm,fun k a c => by
    simpa using (h k a c).mp (d.2 k a c)⟩,
    fun d => ⟨ht,fun k a c => (h k a c).mpr (by simpa using d.2 k a c)⟩⟩

def gauss (C : ℝ) (x : W) := C * Real.exp (-(‖x‖^2)/2)

theorem integral_lim [l.IsCountablyGenerated] (v : Vertices P) (ij : i ≠ j)
    (rt : ∀ k, Tendsto (fun t => r t k) l (𝓝 (P k)))
    (bt : ∀ k, Tendsto (fun t => b t k - b t i) l (𝓝 0))
    (A : Plane W →ₗᵢ[ℝ] W)
    (ran : ∀ x : W, (∃ y, A y = x) ↔ ⟪P j-P i,x⟫ = 0)
    (p : ℝ → W) (B : ℝ → Plane W →ₗᵢ[ℝ] W)
    (eq : ∀ᶠ t in l, ∀ u, ⟪r t i,p t+B t u⟫ + b t i = ⟪r t j,p t+B t u⟫ + b t j)
    (orth : ∀ᶠ t in l, ∀ u, ⟪p t,B t u⟫ = 0)
    (pt : ∀ u, Tendsto (fun t => p t + B t u) l (𝓝 (A u))) (C : ℝ) (pos : 0 < C) :
    Tendsto (fun t => ∫ u, patchDensity (r t) (b t) i j (p t) (B t) (gauss C) u)
      l (𝓝 (∫ u, patchDensity P 0 i j 0 A (gauss C) u)) := by
  classical
  let G (u : Plane W) := gauss C u
  have ub : Integrable G volume := by
    simpa only [G,gauss,zero_add,A.norm_map] using (chart_exp_integrable 0 A).const_mul C
  have bound : ∀ᶠ t in l, ∀ᵐ u : Plane W ∂volume,
      ‖patchDensity (r t) (b t) i j (p t) (B t) (gauss C) u‖ ≤ G u := by
    filter_upwards [orth] with t h
    filter_upwards with u
    unfold patchDensity G gauss
    rw [indicator_apply]
    split_ifs
    · rw [norm_add_sq_real,h,(B t).norm_map,Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖p t‖])) pos.le
    · rw [norm_zero]; positivity
  apply tendsto_integral_filter_of_dominated_convergence G _ bound ub
  · filter_upwards [v.generic ij A ran] with u hu
    have hu' := eventually_pair rt bt (pt u) (eq.mono fun t e => e u)
      ((ran _).mp ⟨u,rfl⟩) hu
    have hc : Continuous (gauss C : W → ℝ) := by unfold gauss;fun_prop
    simp only [patchDensity,indicator_apply,Set.mem_ofPred_eq,zero_add]
    by_cases hh : strictPair P 0 i j (A u)
    · rw [ite_eq_left hh]
      apply ((hc.tendsto _).comp (pt u)).congr'
      filter_upwards [hu'] with t he
      simp only [Function.comp_apply,ite_eq_left (he.mpr hh)]
    · rw [ite_eq_right hh]
      apply tendsto_const_nhds.congr'
      filter_upwards [hu'] with t he
      simp only [ite_eq_right (mt he.mp hh)]
  · exact Eventually.of_forall fun t =>
      (gaussian_patch_integrable (r t) (b t) i j (p t) (B t) C).aestronglyMeasurable

#print axioms eventually_pair
#print axioms integral_lim
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterEndpointArea.lean -/
section
open Set MeasureTheory Filter Topology Submodule WinterCells WinterRadial
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1400000
variable {W V : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype V]
  [MeasurableSpace W] [FiniteDimensional ℝ W]
  {P : V → W} {i j : V} {r : ℝ → V → W} {b : ℝ → V → ℝ}
  {l : Filter ℝ} {μ : V → V → Measure W} {C : ℝ}

omit [FiniteDimensional ℝ W] in
theorem total {q : V → W} {a : V → ℝ} (surf : Area q a (gauss C) μ) (ij : i ≠ j)
    (p : W) (hp : ⟪q i,p⟫ + a i = ⟪q j,p⟫ + a j)
    (A : Plane W →ₗᵢ[ℝ] W)
    (ran : ∀ x : W, (∃ y, A y = x) ↔ ⟪q j-q i,x⟫ = 0) :
    (μ i j).real Set.univ =
      (∫ u, patchDensity q a i j p A (gauss C) u) / ‖q j-q i‖ := by
  have eq := surf.chart i j ij p hp A ran (fun _ => 1) continuous_const
  rw [patchDensity,integral_indicator (patch_measurable q a i j p A)]
  simpa only [one_mul,integral_const,smul_eq_mul,mul_one] using eq

/-- Gaussian surface areas converge, even when the orthogonal lift loses rank
at zero. Only offset differences occur. Each limit is identified by the
actual hyperplane measure of the unperturbed polytope. -/
theorem area_lim [l.IsCountablyGenerated] (v : Vertices P) (ij : i ≠ j)
    (rt : ∀ k, Tendsto (fun t => r t k) l (𝓝 (P k)))
    (bt : ∀ k, Tendsto (fun t => b t k - b t i) l (𝓝 0))
    {ν : ℝ → V → V → Measure W}
    (surf : Area P 0 (gauss C) μ)
    (moving : ∀ᶠ t in l, Area (r t) (b t) (gauss C) (ν t)) :
    Tendsto (fun t => (ν t i j).real Set.univ) l (𝓝 ((μ i j).real Set.univ)) := by
  let d := P j-P i
  let D := fun t => r t j-r t i
  have dn : d ≠ 0 := sub_ne_zero.mpr (v.inj.ne ij.symm)
  have dn' := norm_ne_zero_iff.mpr dn
  have dt : Tendsto D l (𝓝 d) := (rt j).sub (rt i)
  have Dn : ∀ᶠ t in l, D t ≠ 0 := dt.eventually_ne dn
  obtain ⟨A,ran⟩ := area_chart dn
  let B := fun t => (mirror d (D t)).toLinearIsometry.comp A
  have range (t : ℝ) (ne : D t ≠ 0) (x : W) :
      (∃ y, B t y = x) ↔ ⟪D t,x⟫ = 0 := by
    constructor
    · rintro ⟨u,rfl⟩
      exact (mirror_orth dn ne (A u)).mpr ((ran _).mp ⟨u,rfl⟩)
    · intro hx
      let z := (mirror d (D t)).symm x
      have ez : mirror d (D t) z = x := LinearIsometryEquiv.apply_symm_apply _ _
      obtain ⟨u,eu⟩ := (ran z).mpr ((mirror_orth dn ne z).mp (by rwa [ez]))
      refine ⟨u,?_⟩
      change mirror d (D t) (A u) = x
      rw [eu,ez]
  let p := fun t => ((b t i-b t j)/‖D t‖^2) • D t
  have tp : Tendsto p l (𝓝 0) := by
    have tv : Tendsto (fun t => b t i-b t j) l (𝓝 0) := by simpa using (bt j).neg
    simpa only [p,Pi.div_apply,zero_div,zero_smul] using
      (tv.div (dt.norm.pow 2) (pow_ne_zero 2 dn')).smul dt
  have tie (t : ℝ) (ne : D t ≠ 0) : ⟪r t i,p t⟫ + b t i = ⟪r t j,p t⟫ + b t j := by
    have k : ⟪D t,p t⟫ = b t i - b t j := by
      unfold p
      rw [real_inner_smul_right,real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr ne))]
    unfold D at k
    rw [inner_sub_left] at k
    linarith
  have eq : ∀ᶠ t in l, ∀ u, ⟪r t i,p t+B t u⟫ + b t i = ⟪r t j,p t+B t u⟫ + b t j := by
    filter_upwards [Dn] with t ne u
    have h := (range t ne _).mp ⟨u,rfl⟩
    unfold D at h
    rw [inner_sub_left] at h
    rw [inner_add_right,inner_add_right]
    linarith [tie t ne]
  have orth : ∀ᶠ t in l, ∀ u, ⟪p t,B t u⟫ = 0 := by
    filter_upwards [Dn] with t ne u
    unfold p
    rw [real_inner_smul_left,(range t ne _).mp ⟨u,rfl⟩,mul_zero]
  have pt (u) : Tendsto (fun t => p t + B t u) l (𝓝 (A u)) := by
    change Tendsto (fun t => p t + mirror d (D t) (A u)) l (𝓝 (A u))
    simpa only [zero_add] using tp.add (mirror_lim dn dt ((ran (A u)).mp ⟨u,rfl⟩))
  have pos : 0 < C := by simpa [gauss] using surf.pos 0
  rw [total surf ij 0 (by simp) A ran]
  apply ((integral_lim v ij rt bt A ran p B eq orth pt C pos).div dt.norm dn').congr'
  filter_upwards [Dn,moving] with t ne mt
  exact (total mt ij (p t) (tie t ne) (B t) (range t ne)).symm

#print axioms total
#print axioms area_lim
end WinterEndpoint
end
end

/- Source file Formal/Lean/WinterEndpointSlope.lean -/
section
open Set MeasureTheory Filter Topology WinterCells WinterRadial WinterVariation WinterStar
open scoped RealInnerProductSpace
noncomputable section
namespace WinterEndpoint
set_option maxHeartbeats 1350000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {e f : E → V}

/-- Allows arbitrary orientations and arbitrary changes of indexing along the path. -/
theorem ordered (L : Edges e f) (g : V → V → ℝ) (sym : ∀ i j, g i j = g j i) :
    (∑ i, ∑ j ∈ Finset.univ.erase i, g i j) = 2 * ∑ a, g (e a) (f a) := by
  let T (i : V) (a : E) :=
    (if e a = i then g (e a) (f a) else 0) +
    (if f a = i then g (e a) (f a) else 0)
  have row (i : V) : (∑ a, T i a) = ∑ j ∈ Finset.univ.erase i, g i j := by
    refine star_sum L i (g i) (T i) ?_ ?_ ?_
    · intro a h
      rw [←h]
      simp [T, (L.distinct a).symm]
    · intro a h
      rw [←h]
      simpa [T, L.distinct a] using sym (e a) (f a)
    · intro a h n
      simp [T,h,n]
  simp_rw [←row]
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [T,Finset.sum_add_distrib,two_mul]

variable {W Y : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W] [Nonempty V] [MeasurableSpace Y]
  {α : V → ℝ} {r : ℝ → V → W} {b : ℝ → V → ℝ} {s : ℝ} {p : Path α r b}

def formula (r : ℝ → V → W) (μ : V → V → Measure W) :=
  (∑ i, ∑ j ∈ Finset.univ.erase i, (μ i j).real Set.univ * rate r i j) / 4

theorem slope_sheet {k : ℕ} (q : Sheet p s (Fin k)) {hs : s ∈ I} (L : Edges q.e q.f)
    (mat : ∀ u, q.μ u = surfaces p hs (q.e u) (q.f u)) :
    slope p s = formula r (surfaces p hs) := by
  let g (i j) := (surfaces p hs i j).real Set.univ * rate r i j
  have sym (i j) : g i j = g j i := by
    have e : surfaces p hs i j = surfaces p hs j i := (measures_exist p hs).choose_spec.2.2 i j
    unfold g rate d
    rw [e,norm_sub_rev (r 1 i),norm_sub_rev (r 0 i)]
  unfold WinterVariation.slope formula
  rw [q.flux,ordered L _ sym,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold edge g
  rw [mat,real_inner_comm,←moving_chord p hs]
  ring

theorem slope_eq {c : Chart p s Y} {hs : s ∈ I} (a : Analytic c hs) :
    slope p s = formula r (surfaces p hs) :=
  slope_sheet c.z a.pairs a.matched

open Classical in
def laws (p : Path α r b) (s : ℝ) : V → V → Measure W :=
  if h : s ∈ I then surfaces p h else fun _ _ => 0

/-- The factor 1/4 is for ordered pairs. -/
theorem limit_formula (v : Vertices (r 0))
    (all : ∀ s, ∀ hs : s ∈ I, slope p s = formula r (surfaces p hs))
    (bt : ∀ i j, Tendsto (fun s => b s i - b s j) (𝓝[>] 0) (𝓝 0))
    {μ : V → V → Measure W} (surf : Area (r 0) 0 (gauss (scaleFactor W)) μ) :
    Tendsto (slope p) (𝓝[>] 0) (𝓝 (formula r μ)) := by
  have hi : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ I := Ioo_mem_nhdsGT zero_lt_one
  have rt (k) : Tendsto (fun t => r t k) (𝓝[>] 0) (𝓝 (r 0 k)) := by
    have tr := (p.cont 0 (left_mem_Icc.mpr zero_le_one)).tendsto
    have h : Tendsto r (𝓝[>] 0) (𝓝 (r 0)) := by
      exact tr.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
        (hi.mono fun _ h => Ioo_subset_Icc_self h)))
    exact (tendsto_pi_nhds.mp h) k
  have moving : ∀ᶠ t in 𝓝[>] (0:ℝ), Area (r t) (b t) (gauss (scaleFactor W)) (laws p t) := by
    filter_upwards [hi] with s hs
    rw [laws,dite_eq_left hs]
    exact (measures_exist p hs).choose_spec.1
  have ht : Tendsto (fun s => formula r (laws p s)) (𝓝[>] 0) (𝓝 (formula r μ)) := by
    unfold formula
    apply Tendsto.div_const
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j hj => ?_
    exact (area_lim v ((Finset.mem_erase.mp hj).1.symm) rt (fun k => bt k i)
      surf moving).mul_const (rate r i j)
  apply ht.congr'
  filter_upwards [hi] with s hs
  rw [laws,dite_eq_left hs, all s hs]

theorem slope_limit (v : Vertices (r 0))
    (all : ∀ s, ∀ hs : s ∈ I, ∃ c : Chart p s Y, Analytic c hs)
    (bt : ∀ i j, Tendsto (fun s => b s i - b s j) (𝓝[>] 0) (𝓝 0))
    {μ : V → V → Measure W} (surf : Area (r 0) 0 (gauss (scaleFactor W)) μ) :
    Tendsto (slope p) (𝓝[>] 0) (𝓝 (formula r μ)) := by
  apply limit_formula v _ bt surf
  intro t ht
  obtain ⟨_,A⟩ := all t ht
  exact slope_eq A

#print axioms slope_sheet
#print axioms limit_formula
#print axioms ordered
#print axioms slope_eq
#print axioms slope_limit
end WinterEndpoint
end
end
