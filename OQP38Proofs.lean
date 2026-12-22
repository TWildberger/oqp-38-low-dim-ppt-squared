/-
Copyright 2026 Tyler Wildberger.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import OQP38PeresHorodecki
public import OQP38RealignmentCeiling

/-!
# Proof Engine for Open Quantum Problem 38 (`OQP38Proofs.lean`)

Establishes over stock Mathlib `v4.36.0` (`0 sorry`, `0 native_decide`):
1. All twelve upstream `OpenQuantumProblem38` API and entanglement-swapping theorems from
   `FormalConjectures/OpenQuantumProblems/38.lean`.
2. Universal PPT preservation under entanglement swapping (`isPPT_swappedUnnormalized`) and map
   composition (`isPPTMap_comp`), yielding `PPTCompositionConjecture 2 2 2`
   (`ppt_squared_conjecture.variants.dim_two`), `PPTSquareConjecture 2`, arbitrary-middle-dimension
   composition `PPTCompositionConjecture 2 b 2`, arbitrary-middle-dimension qubit-outer swapping
   (`swapping_two_outer`), and sub-qubit factoring (`a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1`).
3. **Singh & Nechita (2022, *Annales Henri Poincaré* 23, 3311–3329, `arXiv:2011.03809`)** arbitrary-
   dimension $\mathrm{PPT}^2$ theorem for all diagonal-unitary covariant (`DUC` / Choi-type) and
   conjugate diagonal-unitary covariant (`CDUC`) PPT maps on $M_d(\mathbb{C})$ for every $d \ge 0$
   (including $d = 3$ and the open dimension $d = 4$).
4. **Universal All-Dimension CCNR / Realignment $\mathrm{PPT}^2$ Ceiling** across all dimensions
   $(a, b, c)$.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder MatrixOrder

namespace OQP38Proofs

noncomputable section

abbrev Operator38 (I : Type*) := Matrix I I ℂ

def IsDensityMatrix38 {A : Type*} [Fintype A] (ρ : Operator38 A) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

def partialTransposeRight38 {A B : Type*} (X : Operator38 (A × B)) : Operator38 (A × B) :=
  fun i j ↦ X (i.1, j.2) (j.1, i.2)

def IsPPT38 {A B : Type*} (X : Operator38 (A × B)) : Prop :=
  X.PosSemidef ∧ (partialTransposeRight38 X).PosSemidef

def IsSeparable38 {A B : Type*} [Fintype A] [Fintype B] (ρ : Operator38 (A × B)) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (X : Fin k → Operator38 A) (Y : Fin k → Operator38 B),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
    (∀ i, IsDensityMatrix38 (X i)) ∧ (∀ i, IsDensityMatrix38 (Y i)) ∧
    ρ = ∑ i, (p i : ℂ) • (X i ⊗ₖ Y i)

def maximallyEntangledOperator38 (B : Type*) [DecidableEq B] : Operator38 (B × B) :=
  let v : B × B → ℂ := fun i ↦ if i.1 = i.2 then 1 else 0
  vecMulVec v (star v)

def bellState38 : Operator38 (Fin 2 × Fin 2) :=
  (2 : ℂ)⁻¹ • maximallyEntangledOperator38 (Fin 2)

def partialTraceMiddle38 {A B C D : Type*} [Fintype B] [Fintype C]
    (X : Operator38 ((A × D) × (B × C))) : Operator38 (A × D) :=
  fun i j ↦ ∑ t, X (i, t) (j, t)

def jointState38 {A B C D : Type*}
    (ρ : Operator38 (A × B)) (τ : Operator38 (C × D)) : Operator38 ((A × D) × (B × C)) :=
  let f := fun (i : (A × D) × (B × C)) ↦ ((i.1.1, i.2.1), (i.2.2, i.1.2))
  (ρ ⊗ₖ τ).submatrix f f

def swappedUnnormalized38 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq D]
    (ρ : Operator38 (A × B)) (τ : Operator38 (C × D)) (M : Operator38 (B × C)) :
    Operator38 (A × D) :=
  partialTraceMiddle38 (jointState38 ρ τ * ((1 : Operator38 (A × D)) ⊗ₖ M))

def successWeight38 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq D]
    (ρ : Operator38 (A × B)) (τ : Operator38 (C × D)) (M : Operator38 (B × C)) : ℂ :=
  (swappedUnnormalized38 ρ τ M).trace

def swappedState38 {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [DecidableEq A] [DecidableEq D]
    (ρ : Operator38 (A × B)) (τ : Operator38 (C × D)) (M : Operator38 (B × C)) :
    Operator38 (A × D) :=
  (successWeight38 ρ τ M)⁻¹ • swappedUnnormalized38 ρ τ M

def choiMatrix38 {A B : Type*} [DecidableEq A] (Φ : Operator38 A →ₗ[ℂ] Operator38 B) :
    Operator38 (A × B) :=
  fun i j ↦ Φ (Matrix.single i.1 j.1 1) i.2 j.2

def IsCompletelyPositive38 {A B : Type*} [DecidableEq A]
    (Φ : Operator38 A →ₗ[ℂ] Operator38 B) : Prop :=
  (choiMatrix38 Φ).PosSemidef

def IsPPTMap38 {A B : Type*} [DecidableEq A] (Φ : Operator38 A →ₗ[ℂ] Operator38 B) : Prop :=
  IsCompletelyPositive38 Φ ∧ (partialTransposeRight38 (choiMatrix38 Φ)).PosSemidef

def IsEntanglementBreaking38 {A B : Type*} [DecidableEq A]
    (Φ : Operator38 A →ₗ[ℂ] Operator38 B) : Prop :=
  ∃ (k : ℕ) (X : Fin k → Operator38 A) (Y : Fin k → Operator38 B),
    (∀ i, (X i).PosSemidef) ∧ (∀ i, (Y i).PosSemidef) ∧ choiMatrix38 Φ = ∑ i, X i ⊗ₖ Y i

def PPTCompositionConjecture38 (a b c : ℕ) : Prop :=
  ∀ (Φ : Operator38 (Fin a) →ₗ[ℂ] Operator38 (Fin b))
    (Ψ : Operator38 (Fin b) →ₗ[ℂ] Operator38 (Fin c)),
    IsPPTMap38 Φ → IsPPTMap38 Ψ → IsEntanglementBreaking38 (Ψ.comp Φ)

def PPTSquareConjecture38 (d : ℕ) : Prop :=
  ∀ Φ : Operator38 (Fin d) →ₗ[ℂ] Operator38 (Fin d),
    IsPPTMap38 Φ → (∀ X, (Φ X).trace = X.trace) → IsEntanglementBreaking38 (Φ.comp Φ)

def IsDiagUnitaryCovariant38 {A : Type*} [Fintype A] [DecidableEq A]
    (Φ : Operator38 A →ₗ[ℂ] Operator38 A) : Prop :=
  ∀ u : A → ℂ, (∀ i, star (u i) * u i = 1) → ∀ X : Operator38 A,
    Φ (diagonal u * X * star (diagonal u)) = diagonal u * Φ X * star (diagonal u)

def IsConjDiagUnitaryCovariant38 {A : Type*} [Fintype A] [DecidableEq A]
    (Φ : Operator38 A →ₗ[ℂ] Operator38 A) : Prop :=
  ∀ u : A → ℂ, (∀ i, star (u i) * u i = 1) → ∀ X : Operator38 A,
    Φ (diagonal u * X * star (diagonal u)) = star (diagonal u) * Φ X * diagonal u

/-! ## Section 1: Upstream `OpenQuantumProblem38` API & Swapping Theorems -/

theorem partialTransposeRight_involutive_proof {A B : Type*} :
    Function.Involutive (@partialTransposeRight38 A B) :=
  fun _ ↦ rfl

theorem isSeparable_kronecker_proof {A B : Type*} [Fintype A] [Fintype B]
    {X : Operator38 A} {Y : Operator38 B}
    (hX : IsDensityMatrix38 X) (hY : IsDensityMatrix38 Y) : IsSeparable38 (X ⊗ₖ Y) :=
  ⟨1, fun _ ↦ 1, fun _ ↦ X, fun _ ↦ Y, by simp, by simp, fun _ ↦ hX, fun _ ↦ hY, by simp⟩

theorem isPPT_of_isSeparable_proof {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Operator38 (A × B)} (h : IsSeparable38 ρ) : IsPPT38 ρ := by
  obtain ⟨k, p, X, Y, hp, _, hX, hY, rfl⟩ := h
  constructor
  · exact posSemidef_sum _ fun i _ ↦
      ((hX i).1.kronecker (hY i).1).smul (Complex.zero_le_real.mpr (hp i))
  · have ht : partialTransposeRight38 (∑ i, (p i : ℂ) • (X i ⊗ₖ Y i)) =
        ∑ i, (p i : ℂ) • (X i ⊗ₖ (Y i)ᵀ) := by
      ext i j
      simp [partialTransposeRight38, Matrix.sum_apply]
    rw [ht]
    exact posSemidef_sum _ fun i _ ↦
      ((hX i).1.kronecker (hY i).1.transpose).smul (Complex.zero_le_real.mpr (hp i))

theorem isDensityMatrix_of_isSeparable_proof {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Operator38 (A × B)} (h : IsSeparable38 ρ) : IsDensityMatrix38 ρ := by
  refine ⟨(isPPT_of_isSeparable_proof h).1, ?_⟩
  obtain ⟨k, p, X, Y, _, hsum, hX, hY, rfl⟩ := h
  simpa [trace_sum, trace_smul, trace_kronecker, (hX _).2, (hY _).2] using
    congrArg Complex.ofReal hsum

theorem isDensityMatrix_bellState_proof : IsDensityMatrix38 bellState38 := by
  constructor
  · exact (posSemidef_vecMulVec_self_star _).smul
      (by norm_num [Complex.nonneg_iff] : 0 ≤ (2 : ℂ)⁻¹)
  · norm_num [bellState38, maximallyEntangledOperator38, trace, diag, Fintype.sum_prod_type,
      Fin.sum_univ_two, vecMulVec]

theorem not_isPPT_bellState_proof : ¬ IsPPT38 bellState38 := by
  intro h
  let v : Fin 2 × Fin 2 → ℂ := fun i ↦ if i = (0, 1) then 1 else if i = (1, 0) then -1 else 0
  have hv := h.2.re_dotProduct_nonneg v
  norm_num [bellState38, maximallyEntangledOperator38, partialTransposeRight38, dotProduct, mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_two, vecMulVec, v] at hv

theorem successWeight_eq_trace_proof {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq D]
    (ρ : Operator38 (A × B)) (τ : Operator38 (C × D)) (M : Operator38 (B × C)) :
    successWeight38 ρ τ M = (jointState38 ρ τ * ((1 : Operator38 (A × D)) ⊗ₖ M)).trace := by
  simp [successWeight38, swappedUnnormalized38, partialTraceMiddle38, trace, diag,
    Fintype.sum_prod_type]

theorem successWeight_nonneg_proof {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq D]
    (ρ : Operator38 (A × B)) (τ : Operator38 (C × D)) (M : Operator38 (B × C))
    (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) (hM : M.PosSemidef) :
    0 ≤ (successWeight38 ρ τ M).re ∧ (successWeight38 ρ τ M).im = 0 := by
  classical
  rw [successWeight_eq_trace_proof]
  have hJ : (jointState38 ρ τ).PosSemidef := (hρ.kronecker hτ).submatrix _
  have hE := (PosSemidef.one (n := A × D) (R := ℂ)).kronecker hM
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  rw [hK, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hJ.mul_mul_conjTranspose_same K).trace_nonneg).imp_right Eq.symm

theorem trace_swappedState_proof {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq D]
    (ρ : Operator38 (A × B)) (τ : Operator38 (C × D)) (M : Operator38 (B × C))
    (hp : successWeight38 ρ τ M ≠ 0) : (swappedState38 ρ τ M).trace = 1 := by
  rw [swappedState38, trace_smul]
  exact inv_mul_cancel₀ hp

theorem swappedUnnormalized_apply_proof {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq D]
    (ρ : Operator38 (A × B)) (τ : Operator38 (C × D)) (M : Operator38 (B × C)) (i j : A × D) :
    swappedUnnormalized38 ρ τ M i j =
      ∑ x : B × C, ∑ y : B × C, ρ (i.1, x.1) (j.1, y.1) * τ (x.2, i.2) (y.2, j.2) * M y x := by
  classical
  simp [swappedUnnormalized38, partialTraceMiddle38, jointState38, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply]

theorem swappedUnnormalized_product_proof {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq D]
    (M : Operator38 (B × C))
    (X : Operator38 A) (Y : Operator38 B) (Z : Operator38 C) (W : Operator38 D) :
    swappedUnnormalized38 (X ⊗ₖ Y) (Z ⊗ₖ W) M = ((Y ⊗ₖ Z) * M).trace • (X ⊗ₖ W) := by
  ext i j
  simp only [swappedUnnormalized_apply_proof, trace, diag, Matrix.mul_apply, Matrix.smul_apply,
    smul_eq_mul, kronecker_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  change (X _ _ * Y _ _) * (Z _ _ * W _ _) * _ = (Y _ _ * Z _ _ * _) * (X _ _ * W _ _)
  ring

theorem swappedUnnormalized_choiMatrix_proof {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (Φ : Operator38 A →ₗ[ℂ] Operator38 B) (Ψ : Operator38 B →ₗ[ℂ] Operator38 C) :
    swappedUnnormalized38 (choiMatrix38 Φ) (choiMatrix38 Ψ) (maximallyEntangledOperator38 B) =
      choiMatrix38 (Ψ.comp Φ) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  let X := Φ (single i j 1)
  have hX : X = ∑ b, ∑ c, X b c • single b c (1 : ℂ) := by
    simpa [Matrix.smul_single] using matrix_eq_sum_single X
  simp [swappedUnnormalized_apply_proof, maximallyEntangledOperator38, vecMulVec,
    Fintype.sum_prod_type, choiMatrix38, mul_ite]
  change (∑ b, ∑ c, X b c * Ψ (single b c 1) u v) = Ψ X u v
  conv_rhs => rw [hX]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-! ## Section 2: Universal PPT Swapping & Low-Dimensional `OpenQuantumProblem38` Variants -/

lemma posSemidef_swappedUnnormalized {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq D]
    {ρ : Operator38 (A × B)} {τ : Operator38 (C × D)} {M : Operator38 (B × C)}
    (hρ : ρ.PosSemidef) (hτ : τ.PosSemidef) (hM : M.PosSemidef) :
    (swappedUnnormalized38 ρ τ M).PosSemidef := by
  classical
  have hJ : (jointState38 ρ τ).PosSemidef := (hρ.kronecker hτ).submatrix _
  have hMt : Mᵀ.PosSemidef := hM.transpose
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hMt.nonneg
  have hM_yx : ∀ x y : B × C, M y x = ∑ t : B × C, star (K t x) * K t y := by
    intro x y
    have h1 := congrFun (congrFun hK x) y
    simpa [Matrix.transpose_apply, Matrix.star_eq_conjTranspose, Matrix.mul_apply,
      conjTranspose_apply] using h1
  let S : B × C → Matrix ((A × D) × (B × C)) (A × D) ℂ :=
    fun t px q ↦ if px.1 = q then K t px.2 else 0
  have hS_apply : ∀ (t : B × C) (i j : A × D),
      ((S t)ᴴ * jointState38 ρ τ * S t) i j =
        ∑ x : B × C, ∑ y : B × C,
          star (K t x) * (ρ (i.1, x.1) (j.1, y.1) * τ (x.2, i.2) (y.2, j.2)) * K t y := by
    intro t i j
    have hInner : ∀ q : A × D, ∀ y : B × C,
        (∑ px : (A × D) × (B × C), star (S t px i) * jointState38 ρ τ px (q, y)) =
          ∑ x : B × C, star (K t x) * jointState38 ρ τ (i, x) (q, y) := by
      intro q y
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [S, apply_ite star, ite_mul]
    simp only [Matrix.mul_apply, conjTranspose_apply]
    rw [Fintype.sum_prod_type]
    simp only [hInner]
    rw [Finset.sum_comm]
    have hOuter : ∀ y : B × C,
        (∑ q : A × D, (∑ x : B × C, star (K t x) * jointState38 ρ τ (i, x) (q, y)) * S t (q, y) j) =
          ∑ x : B × C, star (K t x) * (ρ (i.1, x.1) (j.1, y.1) * τ (x.2, i.2) (y.2, j.2)) *
            K t y := by
      intro y
      simp [S, mul_ite, Finset.sum_mul, jointState38]
    simp only [hOuter]
    exact Finset.sum_comm
  have hEq : swappedUnnormalized38 ρ τ M = ∑ t : B × C, (S t)ᴴ * jointState38 ρ τ * S t := by
    ext i j
    rw [swappedUnnormalized_apply_proof, Matrix.sum_apply]
    simp only [hS_apply, hM_yx]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hEq]
  exact posSemidef_sum _ fun t _ ↦ hJ.conjTranspose_mul_mul_same (S t)

lemma partialTransposeRight_swappedUnnormalized {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq D]
    (ρ : Operator38 (A × B)) (τ : Operator38 (C × D)) (M : Operator38 (B × C)) :
    partialTransposeRight38 (swappedUnnormalized38 ρ τ M) =
      swappedUnnormalized38 ρ (partialTransposeRight38 τ) M := by
  ext i j
  simp [partialTransposeRight38, swappedUnnormalized_apply_proof]

lemma isPPT_swappedUnnormalized {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [DecidableEq A] [DecidableEq D]
    {ρ : Operator38 (A × B)} {τ : Operator38 (C × D)} {M : Operator38 (B × C)}
    (hρ : IsPPT38 ρ) (hτ : IsPPT38 τ) (hM : M.PosSemidef) :
    IsPPT38 (swappedUnnormalized38 ρ τ M) := by
  refine ⟨posSemidef_swappedUnnormalized hρ.1 hτ.1 hM, ?_⟩
  rw [partialTransposeRight_swappedUnnormalized]
  exact posSemidef_swappedUnnormalized hρ.1 hτ.2 hM

lemma isPPTMap_comp {A B C : Type*}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {Φ : Operator38 A →ₗ[ℂ] Operator38 B} {Ψ : Operator38 B →ₗ[ℂ] Operator38 C}
    (hΦ : IsPPTMap38 Φ) (hΨ : IsPPTMap38 Ψ) : IsPPTMap38 (Ψ.comp Φ) := by
  change IsPPT38 (choiMatrix38 (Ψ.comp Φ))
  rw [← swappedUnnormalized_choiMatrix_proof]
  exact isPPT_swappedUnnormalized hΦ hΨ (posSemidef_vecMulVec_self_star _)

theorem ppt_two_outer_proof (b : ℕ) : PPTCompositionConjecture38 2 b 2 := by
  intro Φ Ψ hΦ hΨ
  exact OQP38PeresHorodecki.inSepCone_of_isPPT2 (isPPTMap_comp hΦ hΨ)

theorem ppt_dim_two_proof : PPTCompositionConjecture38 2 2 2 :=
  ppt_two_outer_proof 2

theorem ppt_channel_square_dim_two_proof : PPTSquareConjecture38 2 :=
  fun Φ hΦ _ ↦ ppt_dim_two_proof Φ Φ hΦ hΦ

private lemma psd_mat2_trace_props38 {A : Operator38 (Fin 2)} (hA : A.PosSemidef) :
    0 ≤ A.trace.re ∧ ((A.trace.re : ℝ) : ℂ) = A.trace ∧ (A.trace.re = 0 → A = 0) := by
  have h0 := Complex.nonneg_iff.mp (hA.diag_nonneg (i := 0))
  have h1 := Complex.nonneg_iff.mp (hA.diag_nonneg (i := 1))
  have htr_eq : A.trace = A 0 0 + A 1 1 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  have him : A.trace.im = 0 := by
    rw [htr_eq, Complex.add_im, h0.2.symm, h1.2.symm, add_zero]
  refine ⟨by rw [htr_eq, Complex.add_re]; linarith [h0.1, h1.1], Complex.ext rfl him.symm, ?_⟩
  intro hzero
  rw [htr_eq, Complex.add_re] at hzero
  have h00 : A 0 0 = 0 :=
    Complex.ext (by simp only [Complex.zero_re]; linarith [h0.1, h1.1])
      (by simp only [Complex.zero_im]; exact h0.2.symm)
  have h11 : A 1 1 = 0 :=
    Complex.ext (by simp only [Complex.zero_re]; linarith [h0.1, h1.1])
      (by simp only [Complex.zero_im]; exact h1.2.symm)
  ext i j
  fin_cases i
  · exact OQP38PeresHorodecki.posSemidef_row_eq_zero_of_diag_eq_zero hA h00 j
  · exact OQP38PeresHorodecki.posSemidef_row_eq_zero_of_diag_eq_zero hA h11 j

private lemma isDensityMatrix38_single_zero :
    IsDensityMatrix38 (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ)) :=
  ⟨OQP38PeresHorodecki.posSemidef_single_one 0, Matrix.trace_single_eq_same _ _⟩

lemma isSeparable38_of_isPPT_two_qubit
    (ρ : Operator38 (Fin 2 × Fin 2)) (hρ : IsDensityMatrix38 ρ) (hPPT : IsPPT38 ρ) :
    IsSeparable38 ρ := by
  obtain ⟨k, X, Y, hX, hY, hsum⟩ := OQP38PeresHorodecki.inSepCone_of_isPPT2 hPPT
  let tx : Fin k → ℝ := fun i ↦ ((X i).trace).re
  let ty : Fin k → ℝ := fun i ↦ ((Y i).trace).re
  let p : Fin k → ℝ := fun i ↦ tx i * ty i
  let α : Fin k → Operator38 (Fin 2) := fun i ↦
    if tx i = 0 then Matrix.single 0 0 1 else (((tx i)⁻¹ : ℝ) : ℂ) • X i
  let β : Fin k → Operator38 (Fin 2) := fun i ↦
    if ty i = 0 then Matrix.single 0 0 1 else (((ty i)⁻¹ : ℝ) : ℂ) • Y i
  have hX_props : ∀ i, 0 ≤ tx i ∧ ((tx i : ℝ) : ℂ) = (X i).trace ∧ (tx i = 0 → X i = 0) :=
    fun i ↦ psd_mat2_trace_props38 (hX i)
  have hY_props : ∀ i, 0 ≤ ty i ∧ ((ty i : ℝ) : ℂ) = (Y i).trace ∧ (ty i = 0 → Y i = 0) :=
    fun i ↦ psd_mat2_trace_props38 (hY i)
  have hα_dm : ∀ i, IsDensityMatrix38 (α i) := by
    intro i; dsimp only [α]
    by_cases h0 : tx i = 0
    · simp only [h0, ↓reduceIte]; exact isDensityMatrix38_single_zero
    · simp only [h0, ↓reduceIte]
      refine ⟨(hX i).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (hX_props i).1)), ?_⟩
      rw [Matrix.trace_smul, ← (hX_props i).2.1, smul_eq_mul]
      exact_mod_cast inv_mul_cancel₀ h0
  have hβ_dm : ∀ i, IsDensityMatrix38 (β i) := by
    intro i; dsimp only [β]
    by_cases h0 : ty i = 0
    · simp only [h0, ↓reduceIte]; exact isDensityMatrix38_single_zero
    · simp only [h0, ↓reduceIte]
      refine ⟨(hY i).smul (Complex.zero_le_real.mpr (inv_nonneg.mpr (hY_props i).1)), ?_⟩
      rw [Matrix.trace_smul, ← (hY_props i).2.1, smul_eq_mul]
      exact_mod_cast inv_mul_cancel₀ h0
  have hterm : ∀ i, (p i : ℂ) • (α i ⊗ₖ β i) = X i ⊗ₖ Y i := by
    intro i
    by_cases hx0 : tx i = 0
    · ext a b; simp [p, hx0, (hX_props i).2.2 hx0]
    · by_cases hy0 : ty i = 0
      · ext a b; simp [p, hy0, (hY_props i).2.2 hy0]
      · dsimp only [p, α, β]
        simp only [hx0, hy0, ↓reduceIte]
        ext a b
        simp only [Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
        have hxC : ((tx i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
        have hyC : ((ty i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0
        push_cast
        field_simp [hxC, hyC]
  have hρ_eq : ρ = ∑ i, (p i : ℂ) • (α i ⊗ₖ β i) := by
    rw [hsum]
    exact Finset.sum_congr rfl fun i _ ↦ (hterm i).symm
  have hp_sum : ∑ i, p i = 1 := by
    have htr_eq := congrArg (fun M : Operator38 (Fin 2 × Fin 2) ↦ M.trace.re) hρ_eq
    rw [hρ.2] at htr_eq
    simp only [Complex.one_re, Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker,
      (hα_dm _).2, (hβ_dm _).2, mul_one, smul_eq_mul, Complex.re_sum, Complex.ofReal_re] at htr_eq
    simpa using htr_eq.symm
  exact ⟨k, p, α, β, fun i ↦ mul_nonneg (hX_props i).1 (hY_props i).1, hp_sum, hα_dm, hβ_dm, hρ_eq⟩

theorem ppt_swapping_two_outer_proof (b c : ℕ)
    (ρ : Operator38 (Fin 2 × Fin b)) (τ : Operator38 (Fin c × Fin 2))
    (M : Operator38 (Fin b × Fin c))
    (_hρ_dm : IsDensityMatrix38 ρ) (hρ : IsPPT38 ρ)
    (_hτ_dm : IsDensityMatrix38 τ) (hτ : IsPPT38 τ)
    (hM : M.PosSemidef) (hw : successWeight38 ρ τ M ≠ 0) :
    IsSeparable38 (swappedState38 ρ τ M) := by
  have hU_ppt : IsPPT38 (swappedUnnormalized38 ρ τ M) := isPPT_swappedUnnormalized hρ hτ hM
  have hw_nn := successWeight_nonneg_proof ρ τ M hρ.1 hτ.1 hM
  set w : ℝ := (successWeight38 ρ τ M).re
  have hw_eq : successWeight38 ρ τ M = (w : ℂ) :=
    Complex.ext rfl (by simp only [Complex.ofReal_im]; exact hw_nn.2)
  have hw_r_ne : w ≠ 0 := by
    intro h0; apply hw; simp [hw_eq, h0]
  have hw_inv_nn : 0 ≤ (successWeight38 ρ τ M)⁻¹ := by
    rw [hw_eq, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (inv_nonneg.mpr hw_nn.1)
  have hS_ppt : IsPPT38 (swappedState38 ρ τ M) := by
    refine ⟨hU_ppt.1.smul hw_inv_nn, ?_⟩
    have hpt : partialTransposeRight38 (swappedState38 ρ τ M) =
        (successWeight38 ρ τ M)⁻¹ • partialTransposeRight38 (swappedUnnormalized38 ρ τ M) := by
      ext i j; simp [swappedState38, partialTransposeRight38]
    rw [hpt]
    exact hU_ppt.2.smul hw_inv_nn
  have hS_dm : IsDensityMatrix38 (swappedState38 ρ τ M) :=
    ⟨hS_ppt.1, trace_swappedState_proof ρ τ M hw⟩
  exact isSeparable38_of_isPPT_two_qubit (swappedState38 ρ τ M) hS_dm hS_ppt

lemma posSemidef_single_diag_one {I : Type*} [Fintype I] [DecidableEq I] (u : I) :
    (Matrix.single u u (1 : ℂ) : Operator38 I).PosSemidef := by
  rw [← Matrix.diagonal_single]
  exact Matrix.posSemidef_diagonal_iff.mpr fun j ↦ by
    by_cases h : u = j <;> simp [h, eq_comm]

theorem ppt_subqubit_proof {a b c : ℕ} (h : a ≤ 1 ∨ b ≤ 1 ∨ c ≤ 1) :
    PPTCompositionConjecture38 a b c := by
  intro Φ Ψ hΦ hΨ
  have hΘ : IsPPTMap38 (Ψ.comp Φ) := isPPTMap_comp hΦ hΨ
  rcases h with ha | hb | hc
  · rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      ext ⟨i, _⟩ _; exact Fin.elim0 i
    · let X₀ : Operator38 (Fin 1) := Matrix.single 0 0 1
      let Y₀ : Operator38 (Fin c) :=
        (choiMatrix38 (Ψ.comp Φ)).submatrix (fun u ↦ (0, u)) (fun u ↦ (0, u))
      refine ⟨1, fun _ ↦ X₀, fun _ ↦ Y₀, fun _ ↦ posSemidef_single_diag_one 0,
        fun _ ↦ hΘ.1.submatrix _, ?_⟩
      ext ⟨i, u⟩ ⟨j, v⟩
      fin_cases i; fin_cases j
      simp [X₀, Y₀, choiMatrix38, Matrix.single]
  · rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      ext ⟨i, u⟩ ⟨j, v⟩
      have h0 : Φ (Matrix.single i j 1) = 0 := by ext x _; exact Fin.elim0 x
      simp [choiMatrix38, h0]
    · let X₀ : Operator38 (Fin a) :=
        (choiMatrix38 Φ).submatrix (fun i ↦ (i, 0)) (fun i ↦ (i, 0))
      let Y₀ : Operator38 (Fin c) :=
        (choiMatrix38 Ψ).submatrix (fun u ↦ (0, u)) (fun u ↦ (0, u))
      refine ⟨1, fun _ ↦ X₀, fun _ ↦ Y₀, fun _ ↦ hΦ.1.submatrix _,
        fun _ ↦ hΨ.1.submatrix _, ?_⟩
      ext ⟨i, u⟩ ⟨j, v⟩
      have hFin1 : Φ (Matrix.single i j 1) =
          (Φ (Matrix.single i j 1) 0 0) • Matrix.single (0 : Fin 1) 0 (1 : ℂ) := by
        ext r s; fin_cases r; fin_cases s; simp [Matrix.single]
      simp only [choiMatrix38, LinearMap.comp_apply, Fin.sum_univ_one, kronecker_apply, X₀, Y₀,
        submatrix_apply]
      conv_lhs => rw [hFin1]
      rw [LinearMap.map_smul, Matrix.smul_apply, smul_eq_mul]
  · rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
    · refine ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
      ext ⟨_, u⟩ _; exact Fin.elim0 u
    · let X₀ : Operator38 (Fin a) :=
        (choiMatrix38 (Ψ.comp Φ)).submatrix (fun i ↦ (i, 0)) (fun i ↦ (i, 0))
      let Y₀ : Operator38 (Fin 1) := Matrix.single 0 0 1
      refine ⟨1, fun _ ↦ X₀, fun _ ↦ Y₀, fun _ ↦ hΘ.1.submatrix _,
        fun _ ↦ posSemidef_single_diag_one 0, ?_⟩
      ext ⟨i, u⟩ ⟨j, v⟩
      fin_cases u; fin_cases v
      simp [X₀, Y₀, choiMatrix38, Matrix.single]

/-! ## Section 3: Singh & Nechita (2022) Arbitrary-Dimension Covariant $\mathrm{PPT}^2$ Theorem -/

def InSepConeGen {A B : Type*} (C : Operator38 (A × B)) : Prop :=
  ∃ (k : ℕ) (X : Fin k → Operator38 A) (Y : Fin k → Operator38 B),
    (∀ i, (X i).PosSemidef) ∧ (∀ i, (Y i).PosSemidef) ∧ C = ∑ i, X i ⊗ₖ Y i

lemma inSepConeGen_zero {A B : Type*} : InSepConeGen (0 : Operator38 (A × B)) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩

lemma inSepConeGen_single {A B : Type*} {X : Operator38 A} {Y : Operator38 B}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : InSepConeGen (X ⊗ₖ Y) :=
  ⟨1, fun _ ↦ X, fun _ ↦ Y, fun _ ↦ hX, fun _ ↦ hY, by simp⟩

lemma inSepConeGen_add {A B : Type*} {C₁ C₂ : Operator38 (A × B)}
    (h₁ : InSepConeGen C₁) (h₂ : InSepConeGen C₂) : InSepConeGen (C₁ + C₂) := by
  obtain ⟨k₁, X₁, Y₁, hX₁, hY₁, rfl⟩ := h₁
  obtain ⟨k₂, X₂, Y₂, hX₂, hY₂, rfl⟩ := h₂
  refine ⟨k₁ + k₂, Fin.append X₁ X₂, Fin.append Y₁ Y₂, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [Fin.append_left] using hX₁ i₁
    · simpa [Fin.append_right] using hX₂ i₂
  · intro i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i
    · simpa [Fin.append_left] using hY₁ i₁
    · simpa [Fin.append_right] using hY₂ i₂
  · rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right]

lemma inSepConeGen_sum {A B ι : Type*} [DecidableEq ι] (s : Finset ι)
    (F : ι → Operator38 (A × B)) (h : ∀ x ∈ s, InSepConeGen (F x)) :
    InSepConeGen (∑ x ∈ s, F x) := by
  induction s using Finset.induction_on with
  | empty => simpa using inSepConeGen_zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inSepConeGen_add (h a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ h x (Finset.mem_insert_of_mem hx))

lemma inSepConeGen_smul {A B : Type*} [Fintype A] {c : ℝ} (hc : 0 ≤ c)
    {C : Operator38 (A × B)} (h : InSepConeGen C) : InSepConeGen ((c : ℂ) • C) := by
  obtain ⟨k, X, Y, hX, hY, rfl⟩ := h
  refine ⟨k, fun i ↦ (c : ℂ) • X i, Y,
    fun i ↦ (hX i).smul (Complex.zero_le_real.mpr hc), hY, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ext p q
  simp [mul_assoc]

lemma inSepConeGen_diagonal {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {w : A × B → ℝ} (hw : ∀ p, 0 ≤ w p) :
    InSepConeGen (Matrix.diagonal (fun p : A × B ↦ (w p : ℂ))) := by
  rw [← Matrix.sum_single_eq_diagonal]
  refine inSepConeGen_sum Finset.univ _ fun p _ ↦ ?_
  have hEq : Matrix.single p p (w p : ℂ) =
      ((w p : ℂ) • Matrix.single p.1 p.1 (1 : ℂ)) ⊗ₖ Matrix.single p.2 p.2 (1 : ℂ) := by
    simp [Matrix.smul_single, Matrix.single_kronecker_single]
  rw [hEq]
  exact inSepConeGen_single
    ((posSemidef_single_diag_one p.1).smul (Complex.zero_le_real.mpr (hw p)))
    (posSemidef_single_diag_one p.2)

def twoByTwo (a b : ℝ) (m : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j ↦ if i = 0 then (if j = 0 then (a : ℂ) else m) else (if j = 0 then star m else (b : ℂ))

lemma posSemidef_twoByTwo {a b : ℝ} {m : ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hdet : Complex.normSq m ≤ a * b) : (twoByTwo a b m).PosSemidef := by
  by_cases ha0 : a = 0
  · have hm0 : m = 0 := by
      have h0 : Complex.normSq m ≤ 0 := by simpa [ha0] using hdet
      exact Complex.normSq_eq_zero.mp (le_antisymm h0 (Complex.normSq_nonneg m))
    let w : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else 1
    have hEq : twoByTwo a b m = (b : ℂ) • vecMulVec w (star w) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [twoByTwo, w, ha0, hm0, vecMulVec]
    rw [hEq]
    exact (posSemidef_vecMulVec_self_star w).smul (Complex.zero_le_real.mpr hb)
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
    let w₁ : Fin 2 → ℂ := fun i ↦ if i = 0 then (a : ℂ) else star m
    let w₂ : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else 1
    let r : ℝ := b - a⁻¹ * Complex.normSq m
    have hr : 0 ≤ r := by
      have hmul : a⁻¹ * Complex.normSq m ≤ a⁻¹ * (a * b) :=
        mul_le_mul_of_nonneg_left hdet (inv_nonneg.mpr ha_pos.le)
      rw [inv_mul_cancel_left₀ ha0] at hmul
      dsimp [r]; linarith
    have hnorm : (starRingEnd ℂ) m * m = (Complex.normSq m : ℂ) := by
      rw [mul_comm, Complex.mul_conj]
    have hEq : twoByTwo a b m =
        ((a⁻¹ : ℝ) : ℂ) • vecMulVec w₁ (star w₁) + (r : ℂ) • vecMulVec w₂ (star w₂) := by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [twoByTwo, w₁, w₂, vecMulVec]; field_simp [haC]
      · simp [twoByTwo, w₁, w₂, vecMulVec]; field_simp [haC]
      · simp [twoByTwo, w₁, w₂, vecMulVec]; field_simp [haC]
      · simp [twoByTwo, w₁, w₂, vecMulVec, hnorm, r]
    rw [hEq]
    exact ((posSemidef_vecMulVec_self_star w₁).smul
        (Complex.zero_le_real.mpr (inv_nonneg.mpr ha_pos.le))).add
      ((posSemidef_vecMulVec_self_star w₂).smul (Complex.zero_le_real.mpr hr))

def E_diag2 : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun r p ↦ if p = (r, r) then 1 else 0

def E_anti2 : Matrix (Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun r p ↦ if p = (r, if r = 0 then 1 else 0) then 1 else 0

def twoQubitX (c00 c11 d01 d10 : ℝ) (m : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  E_diag2ᴴ * twoByTwo c00 c11 m * E_diag2 + E_anti2ᴴ * twoByTwo d01 d10 0 * E_anti2

lemma inSepCone_twoQubitX {c00 c11 d01 d10 : ℝ} {m : ℂ}
    (hc00 : 0 ≤ c00) (hc11 : 0 ≤ c11) (hd01 : 0 ≤ d01) (hd10 : 0 ≤ d10)
    (hdet1 : Complex.normSq m ≤ c00 * c11) (hdet2 : Complex.normSq m ≤ d01 * d10) :
    OQP38PeresHorodecki.InSepCone (twoQubitX c00 c11 d01 d10 m) := by
  have hPSD : (twoQubitX c00 c11 d01 d10 m).PosSemidef := by
    refine ((posSemidef_twoByTwo hc00 hc11 hdet1).conjTranspose_mul_mul_same E_diag2).add ?_
    exact (posSemidef_twoByTwo hd01 hd10 (by simp; positivity)).conjTranspose_mul_mul_same E_anti2
  have hPT_eq : OQP38PeresHorodecki.partialTransposeRight2 (twoQubitX c00 c11 d01 d10 m) =
      E_diag2ᴴ * twoByTwo c00 c11 0 * E_diag2 + E_anti2ᴴ * twoByTwo d01 d10 m * E_anti2 := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [OQP38PeresHorodecki.partialTransposeRight2, twoQubitX, E_diag2, E_anti2, twoByTwo,
        Matrix.mul_apply, Fin.sum_univ_two]
  have hPT : (OQP38PeresHorodecki.partialTransposeRight2 (twoQubitX c00 c11 d01 d10 m)).PosSemidef := by
    rw [hPT_eq]
    refine ((posSemidef_twoByTwo hc00 hc11 (by simp; positivity)).conjTranspose_mul_mul_same
      E_diag2).add ?_
    exact (posSemidef_twoByTwo hd01 hd10 hdet2).conjTranspose_mul_mul_same E_anti2
  exact OQP38PeresHorodecki.inSepCone_of_isPPT2 ⟨hPSD, hPT⟩

def embed2 {I : Type*} [DecidableEq I] (i j : I) : Matrix (Fin 2) I ℂ :=
  fun r x ↦ if (if r = 0 then i else j) = x then 1 else 0

lemma inSepConeGen_lift2 {I : Type*} [Fintype I] [DecidableEq I] (i j : I)
    {C2 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ}
    (hC2 : OQP38PeresHorodecki.InSepCone C2) :
    InSepConeGen ((embed2 i j ⊗ₖ embed2 i j)ᴴ * C2 * (embed2 i j ⊗ₖ embed2 i j)) := by
  obtain ⟨k, X, Y, hX, hY, rfl⟩ := hC2
  refine ⟨k, fun r ↦ (embed2 i j)ᴴ * X r * embed2 i j,
    fun r ↦ (embed2 i j)ᴴ * Y r * embed2 i j,
    fun r ↦ (hX r).conjTranspose_mul_mul_same (embed2 i j),
    fun r ↦ (hY r).conjTranspose_mul_mul_same (embed2 i j), ?_⟩
  have hsum : ∀ s : Finset (Fin k),
      (embed2 i j ⊗ₖ embed2 i j)ᴴ * (∑ r ∈ s, X r ⊗ₖ Y r) *
        (embed2 i j ⊗ₖ embed2 i j) =
      ∑ r ∈ s, (embed2 i j ⊗ₖ embed2 i j)ᴴ * (X r ⊗ₖ Y r) * (embed2 i j ⊗ₖ embed2 i j) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Matrix.mul_add, Matrix.add_mul, ih]
  rw [hsum Finset.univ]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

lemma lift2_twoQubitX_apply {I : Type*} [Fintype I] [DecidableEq I]
    (i j : I) (c00 c11 d01 d10 : ℝ) (m : ℂ) (p q : I × I) :
    ((embed2 i j ⊗ₖ embed2 i j)ᴴ * twoQubitX c00 c11 d01 d10 m *
      (embed2 i j ⊗ₖ embed2 i j)) p q =
      (if p = (i, i) ∧ q = (i, i) then (c00 : ℂ) else 0) +
      (if p = (j, j) ∧ q = (j, j) then (c11 : ℂ) else 0) +
      (if p = (i, i) ∧ q = (j, j) then m else 0) +
      (if p = (j, j) ∧ q = (i, i) then star m else 0) +
      (if p = (i, j) ∧ q = (i, j) then (d01 : ℂ) else 0) +
      (if p = (j, i) ∧ q = (j, i) then (d10 : ℂ) else 0) := by
  let K : Matrix (Fin 2 × Fin 2) (I × I) ℂ := embed2 i j ⊗ₖ embed2 i j
  have hSplit : Kᴴ * twoQubitX c00 c11 d01 d10 m * K =
      (E_diag2 * K)ᴴ * twoByTwo c00 c11 m * (E_diag2 * K) +
      (E_anti2 * K)ᴴ * twoByTwo d01 d10 0 * (E_anti2 * K) := by
    dsimp [twoQubitX]
    simp only [Matrix.mul_add, Matrix.add_mul, conjTranspose_mul, Matrix.mul_assoc]
  have hDiag : ∀ (r : Fin 2) (z : I × I),
      (E_diag2 * K) r z = if z = (if r = 0 then (i, i) else (j, j)) then 1 else 0 := by
    intro r ⟨z₁, z₂⟩
    fin_cases r
    · by_cases hz1 : z₁ = i <;> by_cases hz2 : z₂ = i
      · rw [hz1, hz2]; simp [E_diag2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
      · have h2 : i ≠ z₂ := fun h ↦ hz2 h.symm
        simp [E_diag2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz2, h2]
      · have h1 : i ≠ z₁ := fun h ↦ hz1 h.symm
        simp [E_diag2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz1, h1]
      · have h1 : i ≠ z₁ := fun h ↦ hz1 h.symm
        simp [E_diag2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz1, h1]
    · by_cases hz1 : z₁ = j <;> by_cases hz2 : z₂ = j
      · rw [hz1, hz2]; simp [E_diag2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
      · have h2 : j ≠ z₂ := fun h ↦ hz2 h.symm
        simp [E_diag2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz2, h2]
      · have h1 : j ≠ z₁ := fun h ↦ hz1 h.symm
        simp [E_diag2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz1, h1]
      · have h1 : j ≠ z₁ := fun h ↦ hz1 h.symm
        simp [E_diag2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz1, h1]
  have hAnti : ∀ (r : Fin 2) (z : I × I),
      (E_anti2 * K) r z = if z = (if r = 0 then (i, j) else (j, i)) then 1 else 0 := by
    intro r ⟨z₁, z₂⟩
    fin_cases r
    · by_cases hz1 : z₁ = i <;> by_cases hz2 : z₂ = j
      · rw [hz1, hz2]; simp [E_anti2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
      · have h2 : j ≠ z₂ := fun h ↦ hz2 h.symm
        simp [E_anti2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz2, h2]
      · have h1 : i ≠ z₁ := fun h ↦ hz1 h.symm
        simp [E_anti2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz1, h1]
      · have h1 : i ≠ z₁ := fun h ↦ hz1 h.symm
        simp [E_anti2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz1, h1]
    · by_cases hz1 : z₁ = j <;> by_cases hz2 : z₂ = i
      · rw [hz1, hz2]; simp [E_anti2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]
      · have h2 : i ≠ z₂ := fun h ↦ hz2 h.symm
        simp [E_anti2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz2, h2]
      · have h1 : j ≠ z₁ := fun h ↦ hz1 h.symm
        simp [E_anti2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz1, h1]
      · have h1 : j ≠ z₁ := fun h ↦ hz1 h.symm
        simp [E_anti2, K, embed2, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply, hz1, h1]
  change (Kᴴ * twoQubitX c00 c11 d01 d10 m * K) p q = _
  rw [hSplit, Matrix.add_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Fin.sum_univ_two, Fin.isValue,
    hDiag, hAnti, twoByTwo, ↓reduceIte, one_ne_zero, apply_ite star, star_one, star_zero]
  have hIteAdd : ∀ (Q : Prop) [Decidable Q] (a b : ℂ),
      (if Q then a + b else 0) = (if Q then a else 0) + (if Q then b else 0) := by
    intro Q _ a b
    by_cases hQ : Q <;> simp [hQ]
  have hCollapse : ∀ (Q P : Prop) [Decidable Q] [Decidable P] (x : ℂ),
      (if Q then (if P then x else 0) else 0) = if P ∧ Q then x else 0 := by
    intro Q P _ _ x
    by_cases hQ : Q <;> by_cases hP : P <;> simp [hQ, hP]
  simp only [mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero,
    add_zero, zero_add, hIteAdd, hCollapse]
  ring

lemma normSq_le_diag_mul_of_posSemidef_fin2 {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M.PosSemidef) :
    Complex.normSq (M 0 1) ≤ (M 0 0).re * (M 1 1).re := by
  have ha := Complex.nonneg_iff.mp (hM.diag_nonneg (i := 0))
  have hb := Complex.nonneg_iff.mp (hM.diag_nonneg (i := 1))
  set a : ℝ := (M 0 0).re
  set b : ℝ := (M 1 1).re
  set m : ℂ := M 0 1
  have ha_eq : M 0 0 = (a : ℂ) := Complex.ext rfl ha.2.symm
  have hb_eq : M 1 1 = (b : ℂ) := Complex.ext rfl hb.2.symm
  have h10 : M 1 0 = star m := by
    simpa [m, conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq 1) 0).symm
  by_cases ha0 : a = 0
  · have h00 : M 0 0 = 0 := by simp [ha_eq, ha0]
    have hm0 : m = 0 := OQP38PeresHorodecki.posSemidef_row_eq_zero_of_diag_eq_zero hM h00 1
    simp [hm0, ha0]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha.1 (Ne.symm ha0)
    let v : Fin 2 → ℂ := fun i ↦ if i = 0 then -m else (a : ℂ)
    have hv : 0 ≤ (star v ⬝ᵥ (M *ᵥ v)).re :=
      (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg v)).1
    have hnorm : star m * m = (Complex.normSq m : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hstar_a : star (a : ℂ) = (a : ℂ) := by simp
    have hEval : star v ⬝ᵥ (M *ᵥ v) = ((a * (a * b - Complex.normSq m) : ℝ) : ℂ) := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Fin.isValue, Pi.star_apply, v,
        ↓reduceIte, one_ne_zero, ha_eq, hb_eq, h10, hstar_a, show M 0 1 = m from rfl]
      calc star (-m) * ((a : ℂ) * -m + m * (a : ℂ)) +
            (a : ℂ) * (star m * -m + (b : ℂ) * (a : ℂ))
          = (a : ℂ) * ((b : ℂ) * (a : ℂ) - star m * m) := by ring
        _ = ((a * (a * b - Complex.normSq m) : ℝ) : ℂ) := by
            rw [hnorm]; push_cast; ring
    rw [hEval, Complex.ofReal_re] at hv
    nlinarith [ha_pos]

lemma diag_conj_apply {I : Type*} [Fintype I] [DecidableEq I]
    (u : I → ℂ) (M : Operator38 I) (x y : I) :
    (diagonal u * M * star (diagonal u)) x y = u x * M x y * star (u y) := by
  have hL : ∀ z : I, (diagonal u * M) x z = u x * M x z := by
    intro z
    simp [Matrix.mul_apply, diagonal_apply, ite_mul, Finset.sum_ite_eq]
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, hL, conjTranspose_apply,
    diagonal_apply, apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

lemma diag_conj_single {I : Type*} [Fintype I] [DecidableEq I]
    (u : I → ℂ) (i j : I) :
    diagonal u * Matrix.single i j (1 : ℂ) * star (diagonal u) =
      (u i * star (u j)) • Matrix.single i j (1 : ℂ) := by
  ext x y
  rw [diag_conj_apply]
  by_cases hx : i = x <;> by_cases hy : j = y <;>
    simp [Matrix.single, hx, hy]

private def phaseSign {I : Type*} [DecidableEq I] (a : I) : I → ℂ :=
  fun m ↦ if m = a then -1 else 1

private lemma phaseSign_unit {I : Type*} [DecidableEq I] (a : I) :
    ∀ m : I, star (phaseSign a m) * phaseSign a m = 1 := by
  intro m; by_cases h : m = a <;> simp [phaseSign, h]

private def phaseI {I : Type*} [DecidableEq I] (a : I) : I → ℂ :=
  fun m ↦ if m = a then Complex.I else 1

private lemma phaseI_unit {I : Type*} [DecidableEq I] (a : I) :
    ∀ m : I, star (phaseI a m) * phaseI a m = 1 := by
  intro m; by_cases h : m = a <;> simp [phaseI, h]

lemma duc_zero_off_support {I : Type*} [Fintype I] [DecidableEq I]
    {Φ : Operator38 I →ₗ[ℂ] Operator38 I} (hDUC : IsDiagUnitaryCovariant38 Φ)
    {i j k l : I} (hOff : ¬ ((i = j ∧ k = l) ∨ (i = k ∧ j = l))) :
    Φ (Matrix.single i j 1) k l = 0 := by
  by_contra hne
  have hEq : ∀ u : I → ℂ, (∀ m, star (u m) * u m = 1) →
      u i * star (u j) = u k * star (u l) := by
    intro u hu
    have h1 := congrFun (congrFun (hDUC u hu (Matrix.single i j 1)) k) l
    rw [diag_conj_single, LinearMap.map_smul, Matrix.smul_apply, smul_eq_mul,
      diag_conj_apply] at h1
    have h2 : (u i * star (u j) - u k * star (u l)) * Φ (Matrix.single i j 1) k l = 0 := by
      rw [sub_mul, h1]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hne)
  have hI_ne : (Complex.I : ℂ) ≠ -Complex.I := by
    intro h; have := congrArg Complex.im h; norm_num at this
  apply hOff
  by_cases hij : i = j
  · subst hij
    refine Or.inl ⟨rfl, ?_⟩
    by_contra hkl
    have htest := hEq (phaseSign k) (phaseSign_unit k)
    by_cases hik : i = k
    · simp [phaseSign, hik, Ne.symm hkl] at htest; norm_num at htest
    · simp [phaseSign, hik, Ne.symm hkl] at htest; norm_num at htest
  · refine Or.inr ?_
    have hkl : k ≠ l := by
      intro h_eq; subst h_eq
      have htest := hEq (phaseSign i) (phaseSign_unit i)
      by_cases hki : k = i
      · simp [phaseSign, Ne.symm hij, hki] at htest; norm_num at htest
      · simp [phaseSign, Ne.symm hij, hki] at htest; norm_num at htest
    have hk_mem : k = i ∨ k = j := by
      by_cases hki : k = i
      · exact Or.inl hki
      · by_cases hkj : k = j
        · exact Or.inr hkj
        · exfalso
          have htest := hEq (phaseSign k) (phaseSign_unit k)
          simp [phaseSign, Ne.symm hki, Ne.symm hkj, Ne.symm hkl] at htest
          norm_num at htest
    have hl_mem : l = i ∨ l = j := by
      by_cases hli : l = i
      · exact Or.inl hli
      · by_cases hlj : l = j
        · exact Or.inr hlj
        · exfalso
          have htest := hEq (phaseSign l) (phaseSign_unit l)
          simp [phaseSign, Ne.symm hli, Ne.symm hlj, hkl] at htest
          norm_num at htest
    rcases hk_mem with rfl | rfl
    · rcases hl_mem with rfl | rfl
      · exact False.elim (hkl rfl)
      · exact ⟨rfl, rfl⟩
    · rcases hl_mem with rfl | rfl
      · exfalso
        have htest := hEq (phaseI l) (phaseI_unit l)
        simp [phaseI, hkl] at htest
        exact hI_ne htest
      · exact False.elim (hkl rfl)

def ducA {I : Type*} [DecidableEq I] (Φ : Operator38 I →ₗ[ℂ] Operator38 I) (k i : I) : ℝ :=
  (Φ (Matrix.single i i 1) k k).re

def ducB {I : Type*} [DecidableEq I] (Φ : Operator38 I →ₗ[ℂ] Operator38 I) (i j : I) : ℂ :=
  Φ (Matrix.single i j 1) i j

lemma duc_ppt_props {I : Type*} [Fintype I] [DecidableEq I]
    {Φ : Operator38 I →ₗ[ℂ] Operator38 I} (hPPT : IsPPTMap38 Φ) :
    (∀ k i : I, 0 ≤ ducA Φ k i ∧ ((ducA Φ k i : ℝ) : ℂ) = Φ (Matrix.single i i 1) k k) ∧
    (∀ i j : I, star (ducB Φ i j) = ducB Φ j i) ∧
    (∀ i j : I, Complex.normSq (ducB Φ i j) ≤ ducA Φ i i * ducA Φ j j) ∧
    (∀ i j : I, i ≠ j → Complex.normSq (ducB Φ i j) ≤ ducA Φ j i * ducA Φ i j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i
    have hd := Complex.nonneg_iff.mp (hPPT.1.diag_nonneg (i := (i, k)))
    dsimp [choiMatrix38] at hd
    exact ⟨hd.1, Complex.ext (Complex.ofReal_re _) (by simp [hd.2])⟩
  · intro i j
    have hh := congrFun (congrFun hPPT.1.isHermitian.eq (j, j)) (i, i)
    simpa [choiMatrix38, ducB, conjTranspose_apply] using hh
  · intro i j
    let f : Fin 2 → I × I := fun r ↦ if r = 0 then (i, i) else (j, j)
    have hSub : ((choiMatrix38 Φ).submatrix f f).PosSemidef := hPPT.1.submatrix f
    have hMinor := normSq_le_diag_mul_of_posSemidef_fin2 hSub
    simpa [f, choiMatrix38, ducA, ducB] using hMinor
  · intro i j _hij
    let g : Fin 2 → I × I := fun r ↦ if r = 0 then (i, j) else (j, i)
    have hSub : ((partialTransposeRight38 (choiMatrix38 Φ)).submatrix g g).PosSemidef :=
      hPPT.2.submatrix g
    have hMinor := normSq_le_diag_mul_of_posSemidef_fin2 hSub
    simpa [g, partialTransposeRight38, choiMatrix38, ducA, ducB] using hMinor

lemma duc_comp_choi_apply {I : Type*} [Fintype I] [DecidableEq I]
    {Φ Ψ : Operator38 I →ₗ[ℂ] Operator38 I}
    (hΦ_duc : IsDiagUnitaryCovariant38 Φ) (hΨ_duc : IsDiagUnitaryCovariant38 Ψ)
    (hΦ_ppt : IsPPTMap38 Φ) (hΨ_ppt : IsPPTMap38 Ψ)
    (x₁ y₁ x₂ y₂ : I) :
    choiMatrix38 (Ψ.comp Φ) (x₁, y₁) (x₂, y₂) =
      if x₁ = x₂ then
        (if y₁ = y₂ then ((∑ m : I, ducA Ψ y₁ m * ducA Φ m x₁ : ℝ) : ℂ) else 0)
      else
        (if x₁ = y₁ ∧ x₂ = y₂ then ducB Ψ x₁ x₂ * ducB Φ x₁ x₂ else 0) := by
  obtain ⟨hA_Φ, -, -, -⟩ := duc_ppt_props hΦ_ppt
  obtain ⟨hA_Ψ, -, -, -⟩ := duc_ppt_props hΨ_ppt
  dsimp only [choiMatrix38, LinearMap.comp_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    have hΦ_diag : Φ (Matrix.single x₁ x₁ 1) =
        ∑ m : I, ((ducA Φ m x₁ : ℝ) : ℂ) • Matrix.single m m (1 : ℂ) := by
      ext r s
      by_cases hrs : r = s
      · subst hrs
        simp [Matrix.sum_apply, Matrix.single, (hA_Φ r x₁).2]
      · have hzero : Φ (Matrix.single x₁ x₁ 1) r s = 0 :=
          duc_zero_off_support hΦ_duc (fun h ↦ hrs (h.elim And.right fun h2 ↦ h2.1.symm.trans h2.2))
        rw [hzero, Matrix.sum_apply]
        symm
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        by_cases hmr : m = r
        · subst hmr; simp [Matrix.single, hrs]
        · simp [Matrix.single, hmr]
    rw [hΦ_diag, map_sum]
    simp only [ ↓reduceIte, LinearMap.map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hy : y₁ = y₂
    · subst hy
      simp only [↓reduceIte, ← (hA_Ψ y₁ _).2]
      push_cast
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hz : Ψ (Matrix.single m m 1) y₁ y₂ = 0 :=
        duc_zero_off_support hΨ_duc (fun h ↦ hy (h.elim And.right fun h2 ↦ h2.1.symm.trans h2.2))
      simp [hz]
  · simp only [hx, ↓reduceIte]
    have hΦ_off : Φ (Matrix.single x₁ x₂ 1) =
        (ducB Φ x₁ x₂) • Matrix.single x₁ x₂ (1 : ℂ) := by
      ext r s
      by_cases hrs : x₁ = r ∧ x₂ = s
      · rcases hrs with ⟨rfl, rfl⟩
        simp [Matrix.single, ducB]
      · have hz : Φ (Matrix.single x₁ x₂ 1) r s = 0 :=
          duc_zero_off_support hΦ_duc fun h ↦ h.elim (fun h1 ↦ hx h1.1) hrs
        rw [hz]
        by_cases hr : r = x₁
        · subst hr
          have hx2s : x₂ ≠ s := fun h ↦ hrs ⟨rfl, h⟩
          simp [Matrix.single, hx2s]
        · have hx1r : x₁ ≠ r := fun h ↦ hr h.symm
          simp [Matrix.single, hx1r]
    rw [hΦ_off, LinearMap.map_smul, Matrix.smul_apply, smul_eq_mul]
    by_cases hy : x₁ = y₁ ∧ x₂ = y₂
    · rcases hy with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte, ducB]
      ring
    · simp only [hy, ↓reduceIte]
      have hz : Ψ (Matrix.single x₁ x₂ 1) y₁ y₂ = 0 :=
        duc_zero_off_support hΨ_duc fun h ↦ h.elim (fun h1 ↦ hx h1.1) hy
      simp [hz]

private lemma duc_pair_ite_diag_same {I : Type*} [DecidableEq I]
    (p1 p2 p3 p4 p5 p6 : I → I → ℂ) (x₁ u v : I) :
    (if u ≠ v then
      ((if (x₁, x₁) = (u, u) ∧ (x₁, x₁) = (u, u) then p1 u v else 0) +
       (if (x₁, x₁) = (v, v) ∧ (x₁, x₁) = (v, v) then p2 u v else 0) +
       (if (x₁, x₁) = (u, u) ∧ (x₁, x₁) = (v, v) then p3 u v else 0) +
       (if (x₁, x₁) = (v, v) ∧ (x₁, x₁) = (u, u) then p4 u v else 0) +
       (if (x₁, x₁) = (u, v) ∧ (x₁, x₁) = (u, v) then p5 u v else 0) +
       (if (x₁, x₁) = (v, u) ∧ (x₁, x₁) = (v, u) then p6 u v else 0))
    else 0) =
      (if u = x₁ then (if v ≠ x₁ then p1 x₁ v else 0) else 0) +
      (if v = x₁ then (if u ≠ x₁ then p2 u x₁ else 0) else 0) := by
  simp only [Prod.mk.injEq, and_self]
  by_cases hu : u = x₁
  · rw [hu]
    by_cases hv : v = x₁
    · rw [hv]; simp
    · have hxv : x₁ ≠ v := fun h ↦ hv h.symm
      simp [hv, hxv]
  · have hxu : x₁ ≠ u := fun h ↦ hu h.symm
    by_cases hv : v = x₁
    · rw [hv]
      simp [hu, hxu]
    · have hxv : x₁ ≠ v := fun h ↦ hv h.symm
      by_cases huv : u = v
      · simp [huv, hv]
      · simp [hu, hv, hxu, hxv, huv]

private lemma duc_pair_ite_diag_diff {I : Type*} [DecidableEq I]
    (p1 p2 p3 p4 p5 p6 : I → I → ℂ) {x₁ y₁ : I} (hxy : x₁ ≠ y₁) (u v : I) :
    (if u ≠ v then
      ((if (x₁, y₁) = (u, u) ∧ (x₁, y₁) = (u, u) then p1 u v else 0) +
       (if (x₁, y₁) = (v, v) ∧ (x₁, y₁) = (v, v) then p2 u v else 0) +
       (if (x₁, y₁) = (u, u) ∧ (x₁, y₁) = (v, v) then p3 u v else 0) +
       (if (x₁, y₁) = (v, v) ∧ (x₁, y₁) = (u, u) then p4 u v else 0) +
       (if (x₁, y₁) = (u, v) ∧ (x₁, y₁) = (u, v) then p5 u v else 0) +
       (if (x₁, y₁) = (v, u) ∧ (x₁, y₁) = (v, u) then p6 u v else 0))
    else 0) =
      (if u = x₁ then (if v = y₁ then p5 x₁ y₁ else 0) else 0) +
      (if u = y₁ then (if v = x₁ then p6 y₁ x₁ else 0) else 0) := by
  have hyx : y₁ ≠ x₁ := hxy.symm
  have hvn : ¬ (x₁ = v ∧ y₁ = v) := fun ⟨h1, h2⟩ ↦ hxy (h1.trans h2.symm)
  simp only [Prod.mk.injEq, and_self]
  by_cases hu : u = x₁
  · rw [hu]
    by_cases hv : v = y₁
    · rw [hv]; simp [hxy, hyx]
    · have hyv : y₁ ≠ v := fun h ↦ hv h.symm
      by_cases hxv : x₁ = v
      · rw [← hxv]; simp [hxy]
      · simp [hxy, hyx, hv, hyv, hxv]
  · have hxu : x₁ ≠ u := fun h ↦ hu h.symm
    by_cases hu2 : u = y₁
    · rw [hu2]
      by_cases hv2 : v = x₁
      · rw [hv2]; simp [hxy, hyx]
      · have hxv : x₁ ≠ v := fun h ↦ hv2 h.symm
        by_cases hyv : y₁ = v
        · rw [← hyv]; simp [hyx]
        · simp [hxy, hyx, hv2, hxv, hyv]
    · have hyu : y₁ ≠ u := fun h ↦ hu2 h.symm
      simp [hu, hxu, hu2, hyu, hvn]

private lemma duc_pair_ite_offdiag {I : Type*} [DecidableEq I]
    (p1 p2 p3 p4 p5 p6 : I → I → ℂ) {x₁ x₂ : I} (hx12 : x₁ ≠ x₂) (u v : I) :
    (if u ≠ v then
      ((if (x₁, x₁) = (u, u) ∧ (x₂, x₂) = (u, u) then p1 u v else 0) +
       (if (x₁, x₁) = (v, v) ∧ (x₂, x₂) = (v, v) then p2 u v else 0) +
       (if (x₁, x₁) = (u, u) ∧ (x₂, x₂) = (v, v) then p3 u v else 0) +
       (if (x₁, x₁) = (v, v) ∧ (x₂, x₂) = (u, u) then p4 u v else 0) +
       (if (x₁, x₁) = (u, v) ∧ (x₂, x₂) = (u, v) then p5 u v else 0) +
       (if (x₁, x₁) = (v, u) ∧ (x₂, x₂) = (v, u) then p6 u v else 0))
    else 0) =
      (if u = x₁ then (if v = x₂ then p3 x₁ x₂ else 0) else 0) +
      (if u = x₂ then (if v = x₁ then p4 x₂ x₁ else 0) else 0) := by
  have hx21 : x₂ ≠ x₁ := hx12.symm
  have hvn : ¬ (x₁ = v ∧ x₂ = v) := fun ⟨h1, h2⟩ ↦ hx12 (h1.trans h2.symm)
  simp only [Prod.mk.injEq, and_self]
  by_cases hu : u = x₁
  · rw [hu]
    by_cases hv : v = x₂
    · rw [hv]; simp [hx12, hx21]
    · have hx2v : x₂ ≠ v := fun h ↦ hv h.symm
      by_cases hxv : x₁ = v
      · rw [← hxv]; simp [hx12]
      · simp [hx12, hx21, hv, hx2v, hxv]
  · have hxu : x₁ ≠ u := fun h ↦ hu h.symm
    by_cases hu2 : u = x₂
    · rw [hu2]
      by_cases hv2 : v = x₁
      · rw [hv2]; simp [hx12, hx21]
      · have hxv : x₁ ≠ v := fun h ↦ hv2 h.symm
        by_cases hx2v : x₂ = v
        · rw [← hx2v]; simp [hx21]
        · simp [hx12, hx21, hv2, hxv, hx2v]
    · have hx2u : x₂ ≠ u := fun h ↦ hu2 h.symm
      simp [hu, hxu, hu2, hx2u, hvn]

theorem singh_nechita_duc_poly {I : Type*} [Fintype I] [DecidableEq I]
    (Φ Ψ : Operator38 I →ₗ[ℂ] Operator38 I)
    (hΦ_duc : IsDiagUnitaryCovariant38 Φ) (hΨ_duc : IsDiagUnitaryCovariant38 Ψ)
    (hΦ : IsPPTMap38 Φ) (hΨ : IsPPTMap38 Ψ) :
    IsEntanglementBreaking38 (Ψ.comp Φ) := by
  obtain ⟨hA_Φ, hB_Φ_herm, hB_Φ_cp, hB_Φ_pt⟩ := duc_ppt_props hΦ
  obtain ⟨hA_Ψ, hB_Ψ_herm, hB_Ψ_cp, hB_Ψ_pt⟩ := duc_ppt_props hΨ
  let diagRem : I × I → ℝ := fun p ↦
    if p.1 = p.2 then ducA Ψ p.1 p.1 * ducA Φ p.1 p.1
    else ∑ m ∈ Finset.univ.filter (fun m : I ↦ m ≠ p.1 ∧ m ≠ p.2), ducA Ψ p.2 m * ducA Φ m p.1
  have hRem_nn : ∀ p : I × I, 0 ≤ diagRem p := by
    intro ⟨i, j⟩
    dsimp [diagRem]
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact mul_nonneg (hA_Ψ j j).1 (hA_Φ j j).1
    · simp only [hij, ↓reduceIte]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (hA_Ψ j m).1 (hA_Φ m i).1
  let pairs : Finset (I × I) := Finset.univ.filter (fun p : I × I ↦ p.1 ≠ p.2)
  let block2 : I → I → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun i j ↦
    twoQubitX
      (ducA Ψ i j * ducA Φ j i)
      (ducA Ψ j i * ducA Φ i j)
      (ducA Ψ j i * ducA Φ i i + ducA Ψ j j * ducA Φ j i)
      (ducA Ψ i i * ducA Φ i j + ducA Ψ i j * ducA Φ j j)
      (ducB Ψ i j * ducB Φ i j)
  let liftPair : I × I → Operator38 (I × I) := fun p ↦
    (embed2 p.1 p.2 ⊗ₖ embed2 p.1 p.2)ᴴ * block2 p.1 p.2 * (embed2 p.1 p.2 ⊗ₖ embed2 p.1 p.2)
  have hPair_sep : ∀ p ∈ pairs, InSepConeGen (((2⁻¹ : ℝ) : ℂ) • liftPair p) := by
    intro ⟨i, j⟩ hp
    have hij : i ≠ j := (Finset.mem_filter.mp hp).2
    have hc00 : 0 ≤ ducA Ψ i j * ducA Φ j i := mul_nonneg (hA_Ψ i j).1 (hA_Φ j i).1
    have hc11 : 0 ≤ ducA Ψ j i * ducA Φ i j := mul_nonneg (hA_Ψ j i).1 (hA_Φ i j).1
    have hd01 : 0 ≤ ducA Ψ j i * ducA Φ i i + ducA Ψ j j * ducA Φ j i :=
      add_nonneg (mul_nonneg (hA_Ψ j i).1 (hA_Φ i i).1) (mul_nonneg (hA_Ψ j j).1 (hA_Φ j i).1)
    have hd10 : 0 ≤ ducA Ψ i i * ducA Φ i j + ducA Ψ i j * ducA Φ j j :=
      add_nonneg (mul_nonneg (hA_Ψ i i).1 (hA_Φ i j).1) (mul_nonneg (hA_Ψ i j).1 (hA_Φ j j).1)
    have hdet1 : Complex.normSq (ducB Ψ i j * ducB Φ i j) ≤
        (ducA Ψ i j * ducA Φ j i) * (ducA Ψ j i * ducA Φ i j) := by
      rw [Complex.normSq_mul]
      calc Complex.normSq (ducB Ψ i j) * Complex.normSq (ducB Φ i j)
          ≤ (ducA Ψ j i * ducA Φ i j + 0) * 0 +
              (ducA Ψ j i * ducA Ψ i j) * (ducA Φ j i * ducA Φ i j) := by
            have h1 := mul_le_mul (hB_Ψ_pt i j hij) (hB_Φ_pt i j hij)
              (Complex.normSq_nonneg _) (mul_nonneg (hA_Ψ j i).1 (hA_Ψ i j).1)
            linarith
        _ = (ducA Ψ i j * ducA Φ j i) * (ducA Ψ j i * ducA Φ i j) := by ring
    have hdet2 : Complex.normSq (ducB Ψ i j * ducB Φ i j) ≤
        (ducA Ψ j i * ducA Φ i i + ducA Ψ j j * ducA Φ j i) *
        (ducA Ψ i i * ducA Φ i j + ducA Ψ i j * ducA Φ j j) := by
      rw [Complex.normSq_mul]
      have hTerm1 : Complex.normSq (ducB Ψ i j) * Complex.normSq (ducB Φ i j) ≤
          (ducA Ψ j i * ducA Ψ i j) * (ducA Φ i i * ducA Φ j j) :=
        mul_le_mul (hB_Ψ_pt i j hij) (hB_Φ_cp i j)
          (Complex.normSq_nonneg _) (mul_nonneg (hA_Ψ j i).1 (hA_Ψ i j).1)
      have hCross_nn : 0 ≤ (ducA Ψ j i * ducA Φ i i) * (ducA Ψ i i * ducA Φ i j) +
          (ducA Ψ j j * ducA Φ j i) * (ducA Ψ i i * ducA Φ i j) +
          (ducA Ψ j j * ducA Φ j i) * (ducA Ψ i j * ducA Φ j j) :=
        add_nonneg
          (add_nonneg
            (mul_nonneg (mul_nonneg (hA_Ψ j i).1 (hA_Φ i i).1)
              (mul_nonneg (hA_Ψ i i).1 (hA_Φ i j).1))
            (mul_nonneg (mul_nonneg (hA_Ψ j j).1 (hA_Φ j i).1)
              (mul_nonneg (hA_Ψ i i).1 (hA_Φ i j).1)))
          (mul_nonneg (mul_nonneg (hA_Ψ j j).1 (hA_Φ j i).1)
            (mul_nonneg (hA_Ψ i j).1 (hA_Φ j j).1))
      linarith
    refine inSepConeGen_smul (by norm_num) ?_
    exact inSepConeGen_lift2 i j (inSepCone_twoQubitX hc00 hc11 hd01 hd10 hdet1 hdet2)
  have hTotal_sep : InSepConeGen
      (Matrix.diagonal (fun p : I × I ↦ (diagRem p : ℂ)) +
        ∑ p ∈ pairs, ((2⁻¹ : ℝ) : ℂ) • liftPair p) :=
    inSepConeGen_add (inSepConeGen_diagonal hRem_nn) (inSepConeGen_sum pairs _ hPair_sep)
  have hSplit1 : ∀ (f : I → ℝ) (x : I),
      f x + (∑ j : I, if j ≠ x then f j else 0) = ∑ j : I, f j := by
    intro f x
    have hpt : ∀ j : I, (if j = x then f j else 0) + (if j ≠ x then f j else 0) = f j := by
      intro j; by_cases hj : j = x <;> simp [hj]
    calc f x + (∑ j : I, if j ≠ x then f j else 0)
        = (∑ j : I, if j = x then f j else 0) + (∑ j : I, if j ≠ x then f j else 0) := by
            simp [Finset.sum_ite_eq']
      _ = ∑ j : I, ((if j = x then f j else 0) + (if j ≠ x then f j else 0)) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ j : I, f j := Finset.sum_congr rfl fun j _ ↦ hpt j
  have hSplit2 : ∀ (f : I → ℝ) (x y : I), x ≠ y →
      (∑ m ∈ Finset.univ.filter (fun m : I ↦ m ≠ x ∧ m ≠ y), f m) + (f x + f y) =
        ∑ m : I, f m := by
    intro f x y hxy
    have hpt : ∀ m : I, (if m ≠ x ∧ m ≠ y then f m else 0) +
        ((if m = x then f m else 0) + (if m = y then f m else 0)) = f m := by
      intro m
      by_cases hmx : m = x
      · subst hmx; simp [hxy]
      · by_cases hmy : m = y
        · subst hmy; simp [hmx]
        · simp [hmx, hmy]
    calc (∑ m ∈ Finset.univ.filter (fun m : I ↦ m ≠ x ∧ m ≠ y), f m) + (f x + f y)
        = (∑ m : I, if m ≠ x ∧ m ≠ y then f m else 0) +
            ((∑ m : I, if m = x then f m else 0) + (∑ m : I, if m = y then f m else 0)) := by
            rw [Finset.sum_filter]; simp [Finset.sum_ite_eq']
      _ = ∑ m : I, ((if m ≠ x ∧ m ≠ y then f m else 0) +
            ((if m = x then f m else 0) + (if m = y then f m else 0))) := by
            simp only [← Finset.sum_add_distrib]
      _ = ∑ m : I, f m := Finset.sum_congr rfl fun m _ ↦ hpt m
  have hEq : choiMatrix38 (Ψ.comp Φ) =
      Matrix.diagonal (fun p : I × I ↦ (diagRem p : ℂ)) +
        ∑ p ∈ pairs, ((2⁻¹ : ℝ) : ℂ) • liftPair p := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    rw [duc_comp_choi_apply hΦ_duc hΨ_duc hΦ hΨ, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.sum_apply]
    have hSumPairs :
        (∑ p ∈ pairs, (((2⁻¹ : ℝ) : ℂ) • liftPair p) (x₁, y₁) (x₂, y₂)) =
          ((2⁻¹ : ℝ) : ℂ) * ∑ u : I, ∑ v : I,
            if u ≠ v then liftPair (u, v) (x₁, y₁) (x₂, y₂) else 0 := by
      simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum, pairs, Finset.sum_filter,
        Fintype.sum_prod_type]
    rw [hSumPairs]
    have hLP : ∀ u v : I, u ≠ v →
        liftPair (u, v) (x₁, y₁) (x₂, y₂) =
          (if (x₁, y₁) = (u, u) ∧ (x₂, y₂) = (u, u) then
            ((ducA Ψ u v * ducA Φ v u : ℝ) : ℂ) else 0) +
          (if (x₁, y₁) = (v, v) ∧ (x₂, y₂) = (v, v) then
            ((ducA Ψ v u * ducA Φ u v : ℝ) : ℂ) else 0) +
          (if (x₁, y₁) = (u, u) ∧ (x₂, y₂) = (v, v) then
            ducB Ψ u v * ducB Φ u v else 0) +
          (if (x₁, y₁) = (v, v) ∧ (x₂, y₂) = (u, u) then
            ducB Ψ v u * ducB Φ v u else 0) +
          (if (x₁, y₁) = (u, v) ∧ (x₂, y₂) = (u, v) then
            ((ducA Ψ v u * ducA Φ u u + ducA Ψ v v * ducA Φ v u : ℝ) : ℂ) else 0) +
          (if (x₁, y₁) = (v, u) ∧ (x₂, y₂) = (v, u) then
            ((ducA Ψ u u * ducA Φ u v + ducA Ψ u v * ducA Φ v v : ℝ) : ℂ) else 0) := by
      intro u v _huv
      dsimp only [liftPair, block2]
      rw [lift2_twoQubitX_apply]
      rw [star_mul, hB_Ψ_herm u v, hB_Φ_herm u v, mul_comm (ducB Φ v u) (ducB Ψ v u)]
    have hDoubleSum :
        (∑ u : I, ∑ v : I, if u ≠ v then liftPair (u, v) (x₁, y₁) (x₂, y₂) else 0) =
          if x₁ = x₂ ∧ y₁ = y₂ then
            (if x₁ = y₁ then
              ((2 * ∑ j : I, if j ≠ x₁ then ducA Ψ x₁ j * ducA Φ j x₁ else 0 : ℝ) : ℂ)
            else
              ((2 * (ducA Ψ y₁ x₁ * ducA Φ x₁ x₁ + ducA Ψ y₁ y₁ * ducA Φ y₁ x₁) : ℝ) : ℂ))
          else if x₁ ≠ x₂ ∧ x₁ = y₁ ∧ x₂ = y₂ then
            (2 : ℂ) * (ducB Ψ x₁ x₂ * ducB Φ x₁ x₂)
          else 0 := by
      have hRewrite :
          (∑ u : I, ∑ v : I, if u ≠ v then liftPair (u, v) (x₁, y₁) (x₂, y₂) else 0) =
            ∑ u : I, ∑ v : I, if u ≠ v then
              ((if (x₁, y₁) = (u, u) ∧ (x₂, y₂) = (u, u) then
                ((ducA Ψ u v * ducA Φ v u : ℝ) : ℂ) else 0) +
              (if (x₁, y₁) = (v, v) ∧ (x₂, y₂) = (v, v) then
                ((ducA Ψ v u * ducA Φ u v : ℝ) : ℂ) else 0) +
              (if (x₁, y₁) = (u, u) ∧ (x₂, y₂) = (v, v) then
                ducB Ψ u v * ducB Φ u v else 0) +
              (if (x₁, y₁) = (v, v) ∧ (x₂, y₂) = (u, u) then
                ducB Ψ v u * ducB Φ v u else 0) +
              (if (x₁, y₁) = (u, v) ∧ (x₂, y₂) = (u, v) then
                ((ducA Ψ v u * ducA Φ u u + ducA Ψ v v * ducA Φ v u : ℝ) : ℂ) else 0) +
              (if (x₁, y₁) = (v, u) ∧ (x₂, y₂) = (v, u) then
                ((ducA Ψ u u * ducA Φ u v + ducA Ψ u v * ducA Φ v v : ℝ) : ℂ) else 0))
            else 0 := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        by_cases huv : u ≠ v
        · simp [huv, hLP u v huv]
        · simp [huv]
      rw [hRewrite]
      by_cases hdiag : x₁ = x₂ ∧ y₁ = y₂
      · rcases hdiag with ⟨rfl, rfl⟩
        have hdiag_self : x₁ = x₁ ∧ y₁ = y₁ := ⟨rfl, rfl⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hdiag_self).elim]
        by_cases hxy : x₁ = y₁
        · subst hxy
          simp only [↓reduceIte]
          have hSumEq :
              (∑ u : I, ∑ v : I,
                if u ≠ v then
                  ((if (x₁, x₁) = (u, u) ∧ (x₁, x₁) = (u, u) then
                    ((ducA Ψ u v * ducA Φ v u : ℝ) : ℂ) else 0) +
                  (if (x₁, x₁) = (v, v) ∧ (x₁, x₁) = (v, v) then
                    ((ducA Ψ v u * ducA Φ u v : ℝ) : ℂ) else 0) +
                  (if (x₁, x₁) = (u, u) ∧ (x₁, x₁) = (v, v) then
                    ducB Ψ u v * ducB Φ u v else 0) +
                  (if (x₁, x₁) = (v, v) ∧ (x₁, x₁) = (u, u) then
                    ducB Ψ v u * ducB Φ v u else 0) +
                  (if (x₁, x₁) = (u, v) ∧ (x₁, x₁) = (u, v) then
                    ((ducA Ψ v u * ducA Φ u u + ducA Ψ v v * ducA Φ v u : ℝ) : ℂ) else 0) +
                  (if (x₁, x₁) = (v, u) ∧ (x₁, x₁) = (v, u) then
                    ((ducA Ψ u u * ducA Φ u v + ducA Ψ u v * ducA Φ v v : ℝ) : ℂ) else 0))
                else 0) =
              (∑ u : I, ∑ v : I,
                if u = x₁ then (if v ≠ x₁ then ((ducA Ψ x₁ v * ducA Φ v x₁ : ℝ) : ℂ) else 0)
                else 0) +
              (∑ u : I, ∑ v : I,
                if v = x₁ then (if u ≠ x₁ then ((ducA Ψ x₁ u * ducA Φ u x₁ : ℝ) : ℂ) else 0)
                else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            exact duc_pair_ite_diag_same
              (fun u v ↦ ((ducA Ψ u v * ducA Φ v u : ℝ) : ℂ))
              (fun u v ↦ ((ducA Ψ v u * ducA Φ u v : ℝ) : ℂ))
              (fun u v ↦ ducB Ψ u v * ducB Φ u v)
              (fun u v ↦ ducB Ψ v u * ducB Φ v u)
              (fun u v ↦ ((ducA Ψ v u * ducA Φ u u + ducA Ψ v v * ducA Φ v u : ℝ) : ℂ))
              (fun u v ↦ ((ducA Ψ u u * ducA Φ u v + ducA Ψ u v * ducA Φ v v : ℝ) : ℂ))
              x₁ u v
          rw [hSumEq]
          have hA1 : (∑ u : I, ∑ v : I,
              if u = x₁ then (if v ≠ x₁ then ((ducA Ψ x₁ v * ducA Φ v x₁ : ℝ) : ℂ) else 0)
              else 0) =
              ∑ j : I, if j ≠ x₁ then ((ducA Ψ x₁ j * ducA Φ j x₁ : ℝ) : ℂ) else 0 := by
            rw [Finset.sum_comm]
            simp [Finset.sum_ite_eq']
          have hA2 : (∑ u : I, ∑ v : I,
              if v = x₁ then (if u ≠ x₁ then ((ducA Ψ x₁ u * ducA Φ u x₁ : ℝ) : ℂ) else 0)
              else 0) =
              ∑ j : I, if j ≠ x₁ then ((ducA Ψ x₁ j * ducA Φ j x₁ : ℝ) : ℂ) else 0 := by
            simp [Finset.sum_ite_eq']
          rw [hA1, hA2]
          simp only [Complex.ofReal_mul, Complex.ofReal_sum, apply_ite Complex.ofReal,
            Complex.ofReal_zero, Complex.ofReal_ofNat]
          ring
        · simp only [hxy, ↓reduceIte]
          have hSumEq :
              (∑ u : I, ∑ v : I,
                if u ≠ v then
                  ((if (x₁, y₁) = (u, u) ∧ (x₁, y₁) = (u, u) then
                    ((ducA Ψ u v * ducA Φ v u : ℝ) : ℂ) else 0) +
                  (if (x₁, y₁) = (v, v) ∧ (x₁, y₁) = (v, v) then
                    ((ducA Ψ v u * ducA Φ u v : ℝ) : ℂ) else 0) +
                  (if (x₁, y₁) = (u, u) ∧ (x₁, y₁) = (v, v) then
                    ducB Ψ u v * ducB Φ u v else 0) +
                  (if (x₁, y₁) = (v, v) ∧ (x₁, y₁) = (u, u) then
                    ducB Ψ v u * ducB Φ v u else 0) +
                  (if (x₁, y₁) = (u, v) ∧ (x₁, y₁) = (u, v) then
                    ((ducA Ψ v u * ducA Φ u u + ducA Ψ v v * ducA Φ v u : ℝ) : ℂ) else 0) +
                  (if (x₁, y₁) = (v, u) ∧ (x₁, y₁) = (v, u) then
                    ((ducA Ψ u u * ducA Φ u v + ducA Ψ u v * ducA Φ v v : ℝ) : ℂ) else 0))
                else 0) =
              (∑ u : I, ∑ v : I,
                if u = x₁ then
                  (if v = y₁ then
                    ((ducA Ψ y₁ x₁ * ducA Φ x₁ x₁ + ducA Ψ y₁ y₁ * ducA Φ y₁ x₁ : ℝ) : ℂ) else 0)
                else 0) +
              (∑ u : I, ∑ v : I,
                if u = y₁ then
                  (if v = x₁ then
                    ((ducA Ψ y₁ y₁ * ducA Φ y₁ x₁ + ducA Ψ y₁ x₁ * ducA Φ x₁ x₁ : ℝ) : ℂ) else 0)
                else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            exact duc_pair_ite_diag_diff
              (fun u v ↦ ((ducA Ψ u v * ducA Φ v u : ℝ) : ℂ))
              (fun u v ↦ ((ducA Ψ v u * ducA Φ u v : ℝ) : ℂ))
              (fun u v ↦ ducB Ψ u v * ducB Φ u v)
              (fun u v ↦ ducB Ψ v u * ducB Φ v u)
              (fun u v ↦ ((ducA Ψ v u * ducA Φ u u + ducA Ψ v v * ducA Φ v u : ℝ) : ℂ))
              (fun u v ↦ ((ducA Ψ u u * ducA Φ u v + ducA Ψ u v * ducA Φ v v : ℝ) : ℂ))
              hxy u v
          rw [hSumEq]
          have hB1 : (∑ u : I, ∑ v : I,
              if u = x₁ then
                (if v = y₁ then
                  ((ducA Ψ y₁ x₁ * ducA Φ x₁ x₁ + ducA Ψ y₁ y₁ * ducA Φ y₁ x₁ : ℝ) : ℂ) else 0)
                else 0) =
              ((ducA Ψ y₁ x₁ * ducA Φ x₁ x₁ + ducA Ψ y₁ y₁ * ducA Φ y₁ x₁ : ℝ) : ℂ) := by
            rw [Finset.sum_comm]
            simp [Finset.sum_ite_eq']
          have hB2 : (∑ u : I, ∑ v : I,
              if u = y₁ then
                (if v = x₁ then
                  ((ducA Ψ y₁ y₁ * ducA Φ y₁ x₁ + ducA Ψ y₁ x₁ * ducA Φ x₁ x₁ : ℝ) : ℂ) else 0)
                else 0) =
              ((ducA Ψ y₁ y₁ * ducA Φ y₁ x₁ + ducA Ψ y₁ x₁ * ducA Φ x₁ x₁ : ℝ) : ℂ) := by
            rw [Finset.sum_comm]
            simp [Finset.sum_ite_eq']
          rw [hB1, hB2]
          push_cast
          ring
      · simp only [hdiag, ↓reduceIte]
        by_cases hoff : x₁ ≠ x₂ ∧ x₁ = y₁ ∧ x₂ = y₂
        · rcases hoff with ⟨hx12, rfl, rfl⟩
          simp only [ne_eq, hx12, not_false_eq_true, and_self, ↓reduceIte]
          have hSumEq :
              (∑ u : I, ∑ v : I,
                if u ≠ v then
                  ((if (x₁, x₁) = (u, u) ∧ (x₂, x₂) = (u, u) then
                    ((ducA Ψ u v * ducA Φ v u : ℝ) : ℂ) else 0) +
                  (if (x₁, x₁) = (v, v) ∧ (x₂, x₂) = (v, v) then
                    ((ducA Ψ v u * ducA Φ u v : ℝ) : ℂ) else 0) +
                  (if (x₁, x₁) = (u, u) ∧ (x₂, x₂) = (v, v) then
                    ducB Ψ u v * ducB Φ u v else 0) +
                  (if (x₁, x₁) = (v, v) ∧ (x₂, x₂) = (u, u) then
                    ducB Ψ v u * ducB Φ v u else 0) +
                  (if (x₁, x₁) = (u, v) ∧ (x₂, x₂) = (u, v) then
                    ((ducA Ψ v u * ducA Φ u u + ducA Ψ v v * ducA Φ v u : ℝ) : ℂ) else 0) +
                  (if (x₁, x₁) = (v, u) ∧ (x₂, x₂) = (v, u) then
                    ((ducA Ψ u u * ducA Φ u v + ducA Ψ u v * ducA Φ v v : ℝ) : ℂ) else 0))
                else 0) =
              (∑ u : I, ∑ v : I,
                if u = x₁ then (if v = x₂ then ducB Ψ x₁ x₂ * ducB Φ x₁ x₂ else 0) else 0) +
              (∑ u : I, ∑ v : I,
                if u = x₂ then (if v = x₁ then ducB Ψ x₁ x₂ * ducB Φ x₁ x₂ else 0) else 0) := by
            simp_rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
            exact duc_pair_ite_offdiag
              (fun u v ↦ ((ducA Ψ u v * ducA Φ v u : ℝ) : ℂ))
              (fun u v ↦ ((ducA Ψ v u * ducA Φ u v : ℝ) : ℂ))
              (fun u v ↦ ducB Ψ u v * ducB Φ u v)
              (fun u v ↦ ducB Ψ v u * ducB Φ v u)
              (fun u v ↦ ((ducA Ψ v u * ducA Φ u u + ducA Ψ v v * ducA Φ v u : ℝ) : ℂ))
              (fun u v ↦ ((ducA Ψ u u * ducA Φ u v + ducA Ψ u v * ducA Φ v v : ℝ) : ℂ))
              hx12 u v
          rw [hSumEq]
          have hC1 : (∑ u : I, ∑ v : I,
              if u = x₁ then (if v = x₂ then ducB Ψ x₁ x₂ * ducB Φ x₁ x₂ else 0) else 0) =
              ducB Ψ x₁ x₂ * ducB Φ x₁ x₂ := by
            rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
          have hC2 : (∑ u : I, ∑ v : I,
              if u = x₂ then (if v = x₁ then ducB Ψ x₁ x₂ * ducB Φ x₁ x₂ else 0) else 0) =
              ducB Ψ x₁ x₂ * ducB Φ x₁ x₂ := by
            rw [Finset.sum_comm]; simp [Finset.sum_ite_eq']
          rw [hC1, hC2]
          ring
        · simp only [hoff, ↓reduceIte]
          refine Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
          by_cases huv : u = v
          · simp [huv]
          · rw [ite_eq_left_iff.mpr fun h ↦ (h huv).elim]
            have h1 : ¬ ((x₁, y₁) = (u, u) ∧ (x₂, y₂) = (u, u)) := by
              rintro ⟨hL, hR⟩; apply hdiag; simp [Prod.ext_iff] at hL hR; exact ⟨by rw [hL.1, hR.1], by rw [hL.2, hR.2]⟩
            have h2 : ¬ ((x₁, y₁) = (v, v) ∧ (x₂, y₂) = (v, v)) := by
              rintro ⟨hL, hR⟩; apply hdiag; simp [Prod.ext_iff] at hL hR; exact ⟨by rw [hL.1, hR.1], by rw [hL.2, hR.2]⟩
            have h3 : ¬ ((x₁, y₁) = (u, u) ∧ (x₂, y₂) = (v, v)) := by
              rintro ⟨hL, hR⟩; apply hoff; simp [Prod.ext_iff] at hL hR
              exact ⟨by rwa [hL.1, hR.1], hL.1.trans hL.2.symm, hR.1.trans hR.2.symm⟩
            have h4 : ¬ ((x₁, y₁) = (v, v) ∧ (x₂, y₂) = (u, u)) := by
              rintro ⟨hL, hR⟩; apply hoff; simp [Prod.ext_iff] at hL hR
              exact ⟨by rw [hL.1, hR.1]; exact Ne.symm huv, hL.1.trans hL.2.symm, hR.1.trans hR.2.symm⟩
            have h5 : ¬ ((x₁, y₁) = (u, v) ∧ (x₂, y₂) = (u, v)) := by
              rintro ⟨hL, hR⟩; apply hdiag; simp [Prod.ext_iff] at hL hR; exact ⟨by rw [hL.1, hR.1], by rw [hL.2, hR.2]⟩
            have h6 : ¬ ((x₁, y₁) = (v, u) ∧ (x₂, y₂) = (v, u)) := by
              rintro ⟨hL, hR⟩; apply hdiag; simp [Prod.ext_iff] at hL hR; exact ⟨by rw [hL.1, hR.1], by rw [hL.2, hR.2]⟩
            rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
                ite_eq_right_iff.mpr fun h ↦ (h2 h).elim,
                ite_eq_right_iff.mpr fun h ↦ (h3 h).elim,
                ite_eq_right_iff.mpr fun h ↦ (h4 h).elim,
                ite_eq_right_iff.mpr fun h ↦ (h5 h).elim,
                ite_eq_right_iff.mpr fun h ↦ (h6 h).elim]
            ring
    rw [hDoubleSum]
    by_cases hx12 : x₁ = x₂
    · subst hx12
      by_cases hy12 : y₁ = y₂
      · subst hy12
        simp only [and_self, ↓reduceIte]
        by_cases hxy : x₁ = y₁
        · subst hxy
          simp only [↓reduceIte, diagRem, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          congr 1
          linarith [hSplit1 (fun j : I ↦ ducA Ψ x₁ j * ducA Φ j x₁) x₁]
        · simp only [hxy, ↓reduceIte, diagRem, ← Complex.ofReal_mul, ← Complex.ofReal_add]
          congr 1
          linarith [hSplit2 (fun m : I ↦ ducA Ψ y₁ m * ducA Φ m x₁) x₁ y₁ hxy]
      · have hne : (x₁, y₁) ≠ (x₁, y₂) := fun h ↦ hy12 (Prod.mk.inj h).2
        simp [hy12, hne]
    · have hne : (x₁, y₁) ≠ (x₂, y₂) := fun h ↦ hx12 (Prod.mk.inj h).1
      simp only [hx12, hne, false_and, ↓reduceIte, zero_add]
      by_cases hy : x₁ = y₁ ∧ x₂ = y₂
      · rcases hy with ⟨rfl, rfl⟩
        simp only [ne_eq, hx12, not_false_eq_true, and_self, ↓reduceIte]
        push_cast; ring
      · simp [hy]
  unfold IsEntanglementBreaking38
  rw [hEq]
  exact hTotal_sep

def transposeLinearMap (I : Type*) : Operator38 I →ₗ[ℂ] Operator38 I where
  toFun X := Xᵀ
  map_add' X Y := Matrix.transpose_add X Y
  map_smul' c X := Matrix.transpose_smul c X

lemma isDUC_comp_transpose_left {I : Type*} [Fintype I] [DecidableEq I]
    {Φ : Operator38 I →ₗ[ℂ] Operator38 I} (h : IsConjDiagUnitaryCovariant38 Φ) :
    IsDiagUnitaryCovariant38 ((transposeLinearMap I).comp Φ) := by
  intro u hu X
  have hU_t : (diagonal u)ᵀ = diagonal u := diagonal_transpose u
  have hUs_t : (star (diagonal u))ᵀ = star (diagonal u) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.star_eq_conjTranspose, hij, eq_comm]
  change (Φ (diagonal u * X * star (diagonal u)))ᵀ =
    diagonal u * (Φ X)ᵀ * star (diagonal u)
  rw [h u hu X, Matrix.transpose_mul, Matrix.transpose_mul, hU_t, hUs_t, ← Matrix.mul_assoc]

lemma isDUC_comp_transpose_right {I : Type*} [Fintype I] [DecidableEq I]
    {Φ : Operator38 I →ₗ[ℂ] Operator38 I} (h : IsConjDiagUnitaryCovariant38 Φ) :
    IsDiagUnitaryCovariant38 (Φ.comp (transposeLinearMap I)) := by
  intro u hu X
  let u' : I → ℂ := fun i ↦ star (u i)
  have hu' : ∀ i, star (u' i) * u' i = 1 := by
    intro i
    change star (star (u i)) * star (u i) = 1
    rw [star_star, mul_comm]
    exact hu i
  have hU' : diagonal u' = star (diagonal u) := by
    ext i j
    by_cases hij : i = j <;> simp [u', hij, eq_comm]
  have hUs' : star (diagonal u') = diagonal u := by
    rw [hU', star_star]
  have hU_t : (diagonal u)ᵀ = diagonal u := diagonal_transpose u
  have hUs_t : (star (diagonal u))ᵀ = star (diagonal u) := by
    rw [← hU', diagonal_transpose]
  change Φ ((diagonal u * X * star (diagonal u))ᵀ) =
    diagonal u * Φ (Xᵀ) * star (diagonal u)
  have hArg : (diagonal u * X * star (diagonal u))ᵀ =
      diagonal u' * Xᵀ * star (diagonal u') := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hUs_t, hU_t, ← hU', ← hUs', ← Matrix.mul_assoc]
  rw [hArg, h u' hu' Xᵀ, hUs', hU']

lemma isPPTMap_comp_transpose_left {I : Type*} [DecidableEq I]
    {Φ : Operator38 I →ₗ[ℂ] Operator38 I} (hΦ : IsPPTMap38 Φ) :
    IsPPTMap38 ((transposeLinearMap I).comp Φ) :=
  ⟨hΦ.2, hΦ.1⟩

lemma isPPTMap_comp_transpose_right {I : Type*} [Fintype I] [DecidableEq I]
    {Φ : Operator38 I →ₗ[ℂ] Operator38 I} (hΦ : IsPPTMap38 Φ) :
    IsPPTMap38 (Φ.comp (transposeLinearMap I)) := by
  have hSingleT : ∀ i j : I, (Matrix.single i j (1 : ℂ))ᵀ = Matrix.single j i (1 : ℂ) := by
    intro i j; ext x y; simp [Matrix.single, and_comm]
  have h1 : choiMatrix38 (Φ.comp (transposeLinearMap I)) =
      (partialTransposeRight38 (choiMatrix38 Φ))ᵀ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [choiMatrix38, transposeLinearMap, partialTransposeRight38, hSingleT]
  have h2 : partialTransposeRight38 (choiMatrix38 (Φ.comp (transposeLinearMap I))) =
      (choiMatrix38 Φ)ᵀ := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp [choiMatrix38, transposeLinearMap, partialTransposeRight38, hSingleT]
  refine ⟨?_, ?_⟩
  · unfold IsCompletelyPositive38; rw [h1]; exact hΦ.2.transpose
  · rw [h2]; exact hΦ.1.transpose

lemma isEntanglementBreaking_of_transpose_left {I : Type*} [Fintype I] [DecidableEq I]
    {Θ : Operator38 I →ₗ[ℂ] Operator38 I}
    (h : IsEntanglementBreaking38 ((transposeLinearMap I).comp Θ)) :
    IsEntanglementBreaking38 Θ := by
  obtain ⟨k, X, Y, hX, hY, hEq⟩ := h
  refine ⟨k, X, fun r ↦ (Y r)ᵀ, hX, fun r ↦ (hY r).transpose, ?_⟩
  ext ⟨i, u⟩ ⟨j, v⟩
  have hc := congrFun (congrFun hEq (i, v)) (j, u)
  simpa [choiMatrix38, transposeLinearMap, Matrix.sum_apply, kronecker_apply] using hc

lemma isEntanglementBreaking_of_transpose_right {I : Type*} [Fintype I] [DecidableEq I]
    {Θ : Operator38 I →ₗ[ℂ] Operator38 I}
    (h : IsEntanglementBreaking38 (Θ.comp (transposeLinearMap I))) :
    IsEntanglementBreaking38 Θ := by
  have hSingleT : ∀ i j : I, (Matrix.single i j (1 : ℂ))ᵀ = Matrix.single j i (1 : ℂ) := by
    intro i j; ext x y; simp [Matrix.single, and_comm]
  obtain ⟨k, X, Y, hX, hY, hEq⟩ := h
  refine ⟨k, fun r ↦ (X r)ᵀ, Y, fun r ↦ (hX r).transpose, hY, ?_⟩
  ext ⟨i, u⟩ ⟨j, v⟩
  have hc := congrFun (congrFun hEq (j, u)) (i, v)
  simpa [choiMatrix38, transposeLinearMap, hSingleT, Matrix.sum_apply, kronecker_apply] using hc

theorem singh_nechita_covariant_poly {I : Type*} [Fintype I] [DecidableEq I]
    (Φ Ψ : Operator38 I →ₗ[ℂ] Operator38 I)
    (hΦ_cov : IsDiagUnitaryCovariant38 Φ ∨ IsConjDiagUnitaryCovariant38 Φ)
    (hΨ_cov : IsDiagUnitaryCovariant38 Ψ ∨ IsConjDiagUnitaryCovariant38 Ψ)
    (hΦ : IsPPTMap38 Φ) (hΨ : IsPPTMap38 Ψ) :
    IsEntanglementBreaking38 (Ψ.comp Φ) := by
  let τ := transposeLinearMap I
  rcases hΦ_cov with hΦ_d | hΦ_c <;> rcases hΨ_cov with hΨ_d | hΨ_c
  · exact singh_nechita_duc_poly Φ Ψ hΦ_d hΨ_d hΦ hΨ
  · apply isEntanglementBreaking_of_transpose_left
    change IsEntanglementBreaking38 ((τ.comp Ψ).comp Φ)
    exact singh_nechita_duc_poly Φ (τ.comp Ψ) hΦ_d (isDUC_comp_transpose_left hΨ_c)
      hΦ (isPPTMap_comp_transpose_left hΨ)
  · apply isEntanglementBreaking_of_transpose_right
    change IsEntanglementBreaking38 (Ψ.comp (Φ.comp τ))
    exact singh_nechita_duc_poly (Φ.comp τ) Ψ (isDUC_comp_transpose_right hΦ_c) hΨ_d
      (isPPTMap_comp_transpose_right hΦ) hΨ
  · have hId : (Ψ.comp τ).comp (τ.comp Φ) = Ψ.comp Φ := by
      ext X i j; rfl
    rw [← hId]
    exact singh_nechita_duc_poly (τ.comp Φ) (Ψ.comp τ)
      (isDUC_comp_transpose_left hΦ_c) (isDUC_comp_transpose_right hΨ_c)
      (isPPTMap_comp_transpose_left hΦ) (isPPTMap_comp_transpose_right hΨ)

theorem singh_nechita_duc_proof (d : ℕ)
    (Φ Ψ : Operator38 (Fin d) →ₗ[ℂ] Operator38 (Fin d))
    (hΦ_duc : IsDiagUnitaryCovariant38 Φ) (hΨ_duc : IsDiagUnitaryCovariant38 Ψ)
    (hΦ : IsPPTMap38 Φ) (hΨ : IsPPTMap38 Ψ) :
    IsEntanglementBreaking38 (Ψ.comp Φ) :=
  singh_nechita_duc_poly Φ Ψ hΦ_duc hΨ_duc hΦ hΨ

theorem singh_nechita_covariant_proof (d : ℕ)
    (Φ Ψ : Operator38 (Fin d) →ₗ[ℂ] Operator38 (Fin d))
    (hΦ_cov : IsDiagUnitaryCovariant38 Φ ∨ IsConjDiagUnitaryCovariant38 Φ)
    (hΨ_cov : IsDiagUnitaryCovariant38 Ψ ∨ IsConjDiagUnitaryCovariant38 Ψ)
    (hΦ : IsPPTMap38 Φ) (hΨ : IsPPTMap38 Ψ) :
    IsEntanglementBreaking38 (Ψ.comp Φ) :=
  singh_nechita_covariant_poly Φ Ψ hΦ_cov hΨ_cov hΦ hΨ

/-! ## Section 4: Universal All-Dimension CCNR / Realignment $\mathrm{PPT}^2$ Ceiling Bridge -/

theorem ccnr_realignment_ceiling_proof (a b c : ℕ)
    (Φ : Operator38 (Fin a) →ₗ[ℂ] Operator38 (Fin b))
    (Ψ : Operator38 (Fin b) →ₗ[ℂ] Operator38 (Fin c))
    (hΦ : IsPPTMap38 Φ) (hΨ : IsPPTMap38 Ψ) :
    OQP38RealignmentCeiling.traceNorm
      (OQP38RealignmentCeiling.realign (choiMatrix38 (Ψ.comp Φ))) ≤
      (choiMatrix38 (Ψ.comp Φ)).trace.re :=
  OQP38RealignmentCeiling.ccnr_traceNorm_choiMatrix_comp_le_trace Φ Ψ hΦ hΨ

end

end OQP38Proofs
