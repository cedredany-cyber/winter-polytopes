module
/- Lean module port of Daniel Kanaan, Winter supplement 1.0.0.
   Imports and visibility changed for Lean 4.36.0. -/
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Le calcul algébrique, son intégration et le passage des tests approchants à
la courbure. L'EDP de densité et les dérivations sous l'intégrale sont des
résultats du texte, représentés ici par des hypothèses explicites.
-/
open MeasureTheory Matrix Filter
open scoped Matrix BigOperators Topology
noncomputable section
namespace WinterGaussian
variable {ι : Type*} [Fintype ι]
local notation "Mat" => Matrix ι ι ℝ

/-- Densité d'énergie de Bochner après suppression des termes positifs. -/
def bochner (l : ℝ) (S : Mat) : ℝ :=
  (1 + l) * trace (Sᵀ * S) + trace (S * S)

/-- Contribution d'un couple ordonné d'indices au complément de carré. -/
def cell (l a b c : ℝ) : ℝ :=
  (2 + l) * ((1 + l) * (b * b) + a * b + 2 * (c * b)) + c * c

theorem pair_square (l a b c : ℝ) :
    2 * (cell l a b c + cell l b a c) =
      ((2 + l) * (a + b) + 2*c)^2 + l*(2+l)*(a-b)^2 := by
  unfold cell
  ring

theorem pair_nonneg {l : ℝ} (hl : 0 ≤ l) (a b c : ℝ) :
    0 ≤ cell l a b c + cell l b a c := by
  have hb : 0 ≤ l*(2+l)*(a-b)^2 :=
    mul_nonneg (mul_nonneg hl (by linarith)) (sq_nonneg _)
  linarith [pair_square l a b c, sq_nonneg ((2 + l) * (a + b) + 2*c)]

/-- Non-négativité de la trace carrée d'une matrice réelle symétrique. -/
theorem symmetric_trace (T : Mat) (hT : ∀ i j, T i j = T j i) :
    0 ≤ trace (T*T) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  rw [hT i j]
  exact mul_self_nonneg _

/-- L'identité de Bochner fait intervenir tr(S²) et non tr(Sᵀ S).
Aucune symétrie n'est requise pour S. -/
theorem matrix_square {l : ℝ} (hl : 0 ≤ l) (S T : Mat)
    (hT : ∀ i j, T i j = T j i) :
    0 ≤ (2+l) * (bochner l S + 2 * trace (T*S)) + trace (T*T) := by
  let f : ι → ι → ℝ := fun i j => cell l (S i j) (S j i) (T i j)
  have he : (2+l) * (bochner l S + 2 * trace (T*S)) + trace (T*T)
      = ∑ i, ∑ j, f i j := by
    simp only [bochner, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    unfold f cell
    rw [hT i j]
  have hn : 0 ≤ ∑ i, ∑ j, (f i j + f j i) := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    unfold f
    rw [hT j i]
    exact pair_nonneg hl _ _ _
  simp only [Finset.sum_add_distrib] at hn
  have hc : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  rw [hc] at hn
  rw [he]
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Intégration exacte de la majoration issue du carré. -/
theorem integrated_square {l : ℝ} (hl : 0 ≤ l)
    (S T : Ω → Mat) (hT : ∀ x i j, T x i j = T x j i)
    (hB : Integrable (fun x => bochner l (S x)) μ)
    (hC : Integrable (fun x => trace (T x * S x)) μ)
    (hE : Integrable (fun x => trace (T x * T x)) μ) :
    0 ≤ (2+l)*((∫ x, bochner l (S x) ∂μ) +
         2*(∫ x, trace (T x * S x) ∂μ)) + (∫ x, trace (T x * T x) ∂μ) := by
  have h : 0 ≤ ∫ x, ((2+l)*(bochner l (S x) + 2*trace (T x * S x)) +
                       trace (T x * T x)) ∂μ := by
    apply integral_nonneg
    intro x
    exact matrix_square hl (S x) (T x) (hT x)
  have hBC : Integrable (fun x => bochner l (S x) + 2*trace (T x * S x)) μ :=
    hB.add (hC.const_mul 2)
  rw [integral_add (hBC.const_mul (2+l)) hE,
    integral_const_mul, integral_add hB (hC.const_mul 2), integral_const_mul] at h
  exact h


/-- Hypothèses analytiques explicites. Un test g donne S, g₂ = ‖Lg‖² et
fg = ⟨f,Lg⟩. La dernière clause décrit la densité de l'image de L en f.
Aucune borne sur f₂ = ‖f‖² n'est supposée. -/
def Approximation (μ : Measure Ω) (l f2 : ℝ) (T : Ω → Mat) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (S : Ω → Mat) (g2 fg : ℝ),
    Integrable (fun x => bochner l (S x)) μ ∧
    Integrable (fun x => trace (T x * S x)) μ ∧
    (∫ x, bochner l (S x) ∂μ) ≤ g2 ∧
    fg = -(∫ x, trace (T x * S x) ∂μ) ∧
    f2 - 2*fg + g2 < ε

/-- Borne de variance conditionnelle, facteur 2+l inclus. -/
theorem variance_bound {l f2 : ℝ} (hl : 0 ≤ l)
    (T : Ω → Mat) (hT : ∀ x i j, T x i j = T x j i)
    (hE : Integrable (fun x => trace (T x * T x)) μ)
    (ha : Approximation μ l f2 T) :
    (2+l)*f2 ≤ ∫ x, trace (T x * T x) ∂μ := by
  have hp : 0 < 2+l := by linarith
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨S, g2, fg, hB, hC, hboch, hlin, hres⟩ := ha (ε / (2+l)) (div_pos hε hp)
  have hsum := integrated_square hl S T hT hB hC hE
  have h1 := (lt_div_iff₀ hp).mp hres
  rw [hlin] at h1
  have h2 := mul_le_mul_of_nonneg_left hboch hp.le
  linarith only [hsum,h1,h2]

/-- Le fait de multiplier avant de diviser évite les dénominateurs. -/
theorem quantitative_curvature {τ l f2 d2 : ℝ} (_hτ : 0 < τ) (hl : 0 ≤ l)
    (T : Ω → Mat) (hT : ∀ x i j, T x i j = T x j i)
    (hE : Integrable (fun x => trace (T x * T x)) μ)
    (ha : Approximation μ l f2 T)
    (hSecond : τ^3*d2 = f2 - (∫ x, trace (T x * T x) ∂μ)/2) :
    2 * (2+l) * (τ^3*d2) ≤ -l * (∫ x, trace (T x * T x) ∂μ) := by
  have hvar := variance_bound hl T hT hE ha
  rw [hSecond]
  linarith only [hvar]

theorem nonpositive_curvature {τ l f2 d2 : ℝ} (hτ : 0 < τ) (hl : 0 ≤ l)
    (T : Ω → Mat) (hT : ∀ x i j, T x i j = T x j i)
    (hE : Integrable (fun x => trace (T x * T x)) μ)
    (ha : Approximation μ l f2 T)
    (hSecond : τ^3*d2 = f2 - (∫ x, trace (T x * T x) ∂μ)/2) :
    d2 ≤ 0 := by
  have curv := quantitative_curvature hτ hl T hT hE ha hSecond
  have hnon : 0 ≤ ∫ x, trace (T x * T x) ∂μ := by
    apply integral_nonneg
    intro x
    exact symmetric_trace (T x) (hT x)
  have hneg : -l * (∫ x, trace (T x * T x) ∂μ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) hnon
  by_contra! h
  have hpos : 0 < 2 * (2+l) * (τ^3*d2) :=
    mul_pos (by linarith only [hl]) (mul_pos (pow_pos hτ _) h)
  exact (not_lt.mpr (curv.trans hneg)) hpos

#print axioms pair_square
#print axioms pair_nonneg
#print axioms symmetric_trace
#print axioms matrix_square
#print axioms integrated_square
#print axioms variance_bound
#print axioms quantitative_curvature
#print axioms nonpositive_curvature



/-! Retour à la covariance log-sum-exp, sans appeler de racine matricielle. -/
section Covariance
variable [DecidableEq ι]

def covariance (u : ι → ℝ) : Mat :=
  Matrix.of fun i j => (if i = j then u i else 0) - u i * u j

def factor (u : ι → ℝ) : Mat :=
  Matrix.of fun i j => Real.sqrt (u i) * ((if i = j then 1 else 0) - u j)

theorem covariance_factor (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hs : ∑ i, u i = 1) :
    (factor u)ᵀ * factor u = covariance u := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, covariance, factor, Matrix.of_apply]
  let a := (if i = j then u i else 0)
  let f := fun k : ι => (if k = i then a else 0) -
    (if k = i then u i * u j else 0) - (if k = j then u i * u j else 0) +
    u k * (u i * u j)
  trans ∑ k, f k
  · apply Finset.sum_congr rfl
    intro k _
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt (hu k)]
    unfold f a
    by_cases h : k = i
    · subst k
      by_cases hij : i = j
      · subst j
        simp
        ring
      · simp [hij]
        ring
    · by_cases hkj : k = j
      · subst k
        simp [h]
        ring
      · simp [h, hkj]
  · unfold f
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hs]
    simp [a]

end Covariance

def compress (C D : Mat) : Mat := C * D * Cᵀ

theorem compress_transpose (C D : Mat) :
    (compress C D)ᵀ = compress C Dᵀ := by
  simp only [compress, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

theorem compressed_trace (C X Y : Mat) :
    trace (compress C X * compress C Y) =
      trace (X * (Cᵀ*C) * Y * (Cᵀ*C)) := by
  simp only [compress, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm C]
  simp only [Matrix.mul_assoc]

theorem compressed_symmetric (C D : Mat) (hD : Dᵀ = D) :
    ∀ i j, compress C D i j = compress C D j i := by
  have ht := compress_transpose C D
  rw [hD] at ht
  intro i j
  exact congrArg (fun A : Mat => A j i) ht

/-- La matrice T peut être construite à partir de D et de la covariance
multinomiale. D est une variation symétrique, éventuellement indéfinie. -/
theorem hessian_square [DecidableEq ι] {l : ℝ} (hl : 0 ≤ l)
    (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (hs : ∑ i, u i = 1)
    (Y D : Mat) (hD : Dᵀ = D) :
    let H := covariance u
    0 ≤ (2+l)*((1+l)*trace (Yᵀ*H*Y*H) + trace (Y*H*Y*H) +
                        2 * trace (D*H*Y*H)) + trace (D*H*D*H) := by
  have h := matrix_square hl (compress (factor u) Y) (compress (factor u) D)
    (compressed_symmetric (factor u) D hD)
  simp only [bochner, compress_transpose, compressed_trace, covariance_factor u hu hs] at h
  exact h

#print axioms covariance_factor
#print axioms compress_transpose
#print axioms compressed_trace
#print axioms compressed_symmetric
#print axioms hessian_square


section Drift
variable [DecidableEq ι]

theorem covariance_zero (u : ι → ℝ) (hs : ∑ i, u i = 1) (i : ι) :
    ∑ j, covariance u i j = 0 := by
  simp [covariance, Finset.sum_sub_distrib, ← Finset.mul_sum, hs]

/-- Partie non gaussienne de la dérive, avant projection modulo les constantes. -/
def drift (u : ι → ℝ) (j : ι) : Mat :=
  Matrix.of fun i m =>
    (if i = j then (if j = m then (1:ℝ) else 0) - u m else 0) -
    (if i = m then u j else 0)

/-- Dérivée formelle de drift en remplaçant ∂ₖuᵢ par Hᵢₖ. -/
def driftDerivative (u : ι → ℝ) (j k : ι) : Mat :=
  Matrix.of fun i m =>
    -(if i = j then covariance u m k else 0) -
     (if i = m then covariance u j k else 0)

/-- H Aⱼ coïncide avec ∂ⱼH dans les coordonnées originales. -/
theorem drift_identity (u : ι → ℝ) (j i m : ι) :
    let H := covariance u
    (H * drift u j) i m =
       (if i = m then H i j else 0) - H i j * u m - u i * H m j := by
  dsimp only
  simp only [Matrix.mul_apply, drift, Matrix.of_apply, mul_sub, mul_ite, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases a : i = m
  · subst m
    by_cases b : i = j
    · subst j
      simp [covariance]
      ring
    · simp [covariance, b, Ne.symm b]
      ring
  · by_cases b : j = m
    · subst j
      simp [covariance, a]
      ring
    · by_cases c : i = j
      · subst j
        simp [covariance, a, Ne.symm a]
        ring
      · simp [covariance, a, b, Ne.symm b, c]
        ring

/-- La dérivée du drift fournit les deux contractions de courbure. -/
theorem drift_curvature (u : ι → ℝ) (j k i m : ι) :
    let H := covariance u;
    -(H * driftDerivative u j k) i m = H j k * H i m + H i j * H k m := by
  dsimp only
  simp only [Matrix.mul_apply, driftDerivative, Matrix.of_apply, mul_sub, mul_neg,
    mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hm : covariance u m k = covariance u k m := by
    by_cases h : m = k
    · subst k
      rfl
    · simp [covariance, h, Ne.symm h, mul_comm]
  rw [hm]
  ring

end Drift

theorem contraction (Y H : Mat) (hH : Hᵀ = H) :
    (∑ k, ∑ j, ((Yᵀ*H*Y) k j * H j k + (Yᵀ*H) k j * (H*Y) k j)) =
      trace (Yᵀ*H*Y*H) + trace (Y*H*Y*H) := by
  have eq : Yᵀ * H = (H*Y)ᵀ := by rw [Matrix.transpose_mul, hH]
  have cyc : trace (Y*H*Y*H) = trace (H*Y*(H*Y)) := by
    rw [Matrix.trace_mul_comm (Y*H*Y)]
    simp only [Matrix.mul_assoc]
  rw [cyc, eq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- Comparaison des courbures pour une hessienne de potentiel gaussien
P = l H + Vᵀ V. Une telle factorisation existe lorsque P ≥ l I et H ≤ I. -/
theorem curvature_floor [DecidableEq ι] (l : ℝ) (Y C V P : Mat)
    (hp : P = l • (Cᵀ*C) + Vᵀ*V) :
    let H := Cᵀ * C
    l * trace (Yᵀ*H*Y*H) ≤ trace (Yᵀ*H*Y*P) := by
  dsimp only
  rw [hp, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul]
  apply le_add_of_nonneg_right
  have sq : 0 ≤ trace ((C*Y*Vᵀ)ᵀ*(C*Y*Vᵀ)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_self_nonneg _
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at sq
  rw [Matrix.trace_mul_comm V] at sq
  simpa only [Matrix.mul_assoc] using sq

#print axioms covariance_zero
#print axioms drift_identity
#print axioms drift_curvature
#print axioms contraction
#print axioms curvature_floor

end WinterGaussian
