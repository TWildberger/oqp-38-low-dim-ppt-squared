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

/-!
# Two-Qubit Peres–Horodecki Separability & PPT Map Composition (`OQP38PeresHorodecki.lean`)

Proves unconditionally over stock Mathlib `v4.36.0`:
1. **Woronowicz (1976) / Peres–Horodecki (1996) Separability Cone Theorem (`inSepCone_of_isPPT2`):**
   Every $4 \times 4$ complex operator `C : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ` with
   `C.PosSemidef` and `(partialTransposeRight2 C).PosSemidef` decomposes as a finite sum
   `C = ∑ i, X i ⊗ₖ Y i` with `(X i).PosSemidef` and `(Y i).PosSemidef`.
2. **Choi Complete-Positivity Preservation & Entanglement-Breaking Composition
   (`ppt_composition_dim_two`):**
   Every qubit PPT linear map `Φ : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` is
   entanglement breaking, and composing `Φ` with any completely positive qubit map `Ψ` yields an
   entanglement-breaking map `Ψ.comp Φ`.
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace OQP38PeresHorodecki

noncomputable section

abbrev Op2 := Matrix (Fin 2) (Fin 2) ℂ
abbrev Op22 := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ
abbrev Vec2 := Fin 2 → ℂ
abbrev Vec22 := Fin 2 × Fin 2 → ℂ

/-- Right partial transpose on `(Fin 2 × Fin 2)`, matching `OpenQuantumProblem38.partialTransposeRight`
definitionally (`rfl`). -/
def partialTransposeRight2 (X : Op22) : Op22 :=
  fun i j ↦ X (i.1, j.2) (j.1, i.2)

/-- Two-qubit PPT predicate, matching `OpenQuantumProblem38.IsPPT` definitionally (`rfl`). -/
def IsPPT2 (X : Op22) : Prop :=
  X.PosSemidef ∧ (partialTransposeRight2 X).PosSemidef

/-- Membership in the two-qubit separable cone `∑ i, X i ⊗ₖ Y i` (`X i, Y i` positive semidefinite). -/
def InSepCone (C : Op22) : Prop :=
  ∃ (k : ℕ) (X : Fin k → Op2) (Y : Fin k → Op2),
    (∀ i, (X i).PosSemidef) ∧ (∀ i, (Y i).PosSemidef) ∧ C = ∑ i, X i ⊗ₖ Y i

/-- Choi matrix of a linear map `Φ : Op2 →ₗ[ℂ] Op2`, matching `OpenQuantumProblem38.choiMatrix`
definitionally (`rfl`). -/
def choiMatrix2 (Φ : Op2 →ₗ[ℂ] Op2) : Op22 :=
  fun i j ↦ Φ (Matrix.single i.1 j.1 1) i.2 j.2

def prodVec (a b : Vec2) : Vec22 :=
  fun p ↦ a p.1 * b p.2

def matOfVec (v : Vec22) : Op2 :=
  fun i j ↦ v (i, j)

def vecOfMat (M : Op2) : Vec22 :=
  fun p ↦ M p.1 p.2

def swapVec (v : Vec22) : Vec22 :=
  fun p ↦ v (p.2, p.1)

def singletMat : Op2 :=
  !![0, 1; -1, 0]

def singletVec : Vec22 :=
  vecOfMat singletMat

/-! ## Section 1: Closure Properties of `InSepCone` and `IsPPT2` -/

lemma partialTransposeRight2_involutive (C : Op22) :
    partialTransposeRight2 (partialTransposeRight2 C) = C :=
  rfl

lemma isPPT2_partialTransposeRight2 {C : Op22} (hC : IsPPT2 C) :
    IsPPT2 (partialTransposeRight2 C) :=
  ⟨hC.2, hC.1⟩

lemma inSepCone_zero : InSepCone 0 :=
  ⟨0, Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, by simp⟩

lemma inSepCone_single {X Y : Op2} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    InSepCone (X ⊗ₖ Y) :=
  ⟨1, fun _ ↦ X, fun _ ↦ Y, fun _ ↦ hX, fun _ ↦ hY, by simp⟩

lemma inSepCone_add {C₁ C₂ : Op22} (h₁ : InSepCone C₁) (h₂ : InSepCone C₂) :
    InSepCone (C₁ + C₂) := by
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

lemma inSepCone_partialTransposeRight2 {C : Op22} (h : InSepCone C) :
    InSepCone (partialTransposeRight2 C) := by
  obtain ⟨k, X, Y, hX, hY, rfl⟩ := h
  refine ⟨k, X, fun i ↦ (Y i)ᵀ, hX, fun i ↦ (hY i).transpose, ?_⟩
  ext i j
  simp [partialTransposeRight2, Matrix.sum_apply]

lemma inSepCone_iff_partialTransposeRight2 {C : Op22} :
    InSepCone (partialTransposeRight2 C) ↔ InSepCone C :=
  ⟨fun h ↦ partialTransposeRight2_involutive C ▸ inSepCone_partialTransposeRight2 h,
   inSepCone_partialTransposeRight2⟩

lemma partialTransposeRight2_kronecker_conj (P Q : Op2) (C : Op22) :
    partialTransposeRight2 ((P ⊗ₖ Q) * C * (P ⊗ₖ Q)ᴴ) =
      (P ⊗ₖ Qᴴᵀ) * partialTransposeRight2 C * (P ⊗ₖ Qᴴᵀ)ᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [partialTransposeRight2, Matrix.mul_apply, conjTranspose_apply, kronecker_apply,
    transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two, star_mul', star_star]
  ring

lemma isPPT2_kronecker_conj (P Q : Op2) {C : Op22} (hC : IsPPT2 C) :
    IsPPT2 ((P ⊗ₖ Q) * C * (P ⊗ₖ Q)ᴴ) := by
  refine ⟨hC.1.mul_mul_conjTranspose_same (P ⊗ₖ Q), ?_⟩
  rw [partialTransposeRight2_kronecker_conj]
  exact hC.2.mul_mul_conjTranspose_same (P ⊗ₖ Qᴴᵀ)

lemma inSepCone_kronecker_conj (P Q : Op2) {C : Op22} (h : InSepCone C) :
    InSepCone ((P ⊗ₖ Q) * C * (P ⊗ₖ Q)ᴴ) := by
  obtain ⟨k, X, Y, hX, hY, rfl⟩ := h
  refine ⟨k, fun i ↦ P * X i * Pᴴ, fun i ↦ Q * Y i * Qᴴ,
    fun i ↦ (hX i).mul_mul_conjTranspose_same P,
    fun i ↦ (hY i).mul_mul_conjTranspose_same Q, ?_⟩
  have hsum : (P ⊗ₖ Q) * (∑ i : Fin k, X i ⊗ₖ Y i) * (P ⊗ₖ Q)ᴴ =
      ∑ i : Fin k, (P ⊗ₖ Q) * (X i ⊗ₖ Y i) * (P ⊗ₖ Q)ᴴ := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul]

lemma inSepCone_of_kronecker_conj {P P' Q Q' : Op2} (hP : P' * P = 1) (hQ : Q' * Q = 1)
    {C : Op22} (h : InSepCone ((P ⊗ₖ Q) * C * (P ⊗ₖ Q)ᴴ)) : InSepCone C := by
  have h1 := inSepCone_kronecker_conj P' Q' h
  have hmul : (P' ⊗ₖ Q') * ((P ⊗ₖ Q) * C * (P ⊗ₖ Q)ᴴ) * (P' ⊗ₖ Q')ᴴ = C := by
    have hL : (P' ⊗ₖ Q') * (P ⊗ₖ Q) = 1 := by
      rw [← mul_kronecker_mul, hP, hQ, one_kronecker_one]
    have hR : (P ⊗ₖ Q)ᴴ * (P' ⊗ₖ Q')ᴴ = 1 := by
      rw [← conjTranspose_mul, hL, conjTranspose_one]
    calc (P' ⊗ₖ Q') * ((P ⊗ₖ Q) * C * (P ⊗ₖ Q)ᴴ) * (P' ⊗ₖ Q')ᴴ
        = ((P' ⊗ₖ Q') * (P ⊗ₖ Q)) * C * ((P ⊗ₖ Q)ᴴ * (P' ⊗ₖ Q')ᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = C := by rw [hL, hR, Matrix.one_mul, Matrix.mul_one]
  rwa [hmul] at h1

/-! ## Section 2: Zero-Diagonal PSD Entries, Base Case `C (0,0) (0,0) = 0`, and Product Kernel -/

lemma posSemidef_col_eq_zero_of_diag_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) {i : n} (hi : M i i = 0) (j : n) :
    M j i = 0 := by
  have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ (M *ᵥ Pi.single i (1 : ℂ)) = 0 := by
    simp [hi]
  have hmv : M *ᵥ Pi.single i (1 : ℂ) = 0 := hM.dotProduct_mulVec_zero_iff.mp hdot
  simpa using congrFun hmv j

lemma posSemidef_row_eq_zero_of_diag_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) {i : n} (hi : M i i = 0) (j : n) :
    M i j = 0 := by
  have hji : M j i = 0 := posSemidef_col_eq_zero_of_diag_eq_zero hM hi j
  have hherm : M i j = star (M j i) := by
    simpa [conjTranspose_apply] using (congrFun (congrFun hM.isHermitian.eq i) j).symm
  simp [hherm, hji]

lemma posSemidef_single_one (r : Fin 2) :
    (Matrix.single r r (1 : ℂ) : Op2).PosSemidef := by
  have heq : (Matrix.single r r (1 : ℂ) : Op2) =
      vecMulVec (Pi.single r (1 : ℂ)) (star (Pi.single r (1 : ℂ))) := by
    ext i j
    fin_cases r <;> fin_cases i <;> fin_cases j <;> simp [Matrix.single, vecMulVec, Pi.single_apply]
  rw [heq]
  exact posSemidef_vecMulVec_self_star _

lemma inSepCone_of_isPPT2_of_zero_topLeft {C : Op22} (hC : IsPPT2 C)
    (h00 : C (0, 0) (0, 0) = 0) : InSepCone C := by
  have hrow00 : ∀ q, C (0, 0) q = 0 := posSemidef_row_eq_zero_of_diag_eq_zero hC.1 h00
  have hcol00 : ∀ p, C p (0, 0) = 0 := posSemidef_col_eq_zero_of_diag_eq_zero hC.1 h00
  have hpt00 : partialTransposeRight2 C (0, 0) (0, 0) = 0 := h00
  have hb10 : C (0, 1) (1, 0) = 0 := by
    have h := posSemidef_row_eq_zero_of_diag_eq_zero hC.2 hpt00 (1, 1)
    simpa [partialTransposeRight2] using h
  have hb10' : C (1, 0) (0, 1) = 0 := by
    have hherm : C (1, 0) (0, 1) = star (C (0, 1) (1, 0)) := by
      simpa [conjTranspose_apply] using (congrFun (congrFun hC.1.isHermitian.eq (1, 0)) (0, 1)).symm
    simp [hherm, hb10]
  have ha11_nn : 0 ≤ (C (0, 1) (0, 1)).re ∧ 0 = (C (0, 1) (0, 1)).im :=
    Complex.nonneg_iff.mp (hC.1.diag_nonneg (i := (0, 1)))
  set a : ℝ := (C (0, 1) (0, 1)).re
  have ha_eq : C (0, 1) (0, 1) = (a : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using ha11_nn.2.symm
  by_cases ha0 : a = 0
  · have hc01 : C (0, 1) (0, 1) = 0 := by simp [ha_eq, ha0]
    have hrow01 : ∀ q, C (0, 1) q = 0 := posSemidef_row_eq_zero_of_diag_eq_zero hC.1 hc01
    have hcol01 : ∀ p, C p (0, 1) = 0 := posSemidef_col_eq_zero_of_diag_eq_zero hC.1 hc01
    let D : Op2 := C.submatrix (fun r ↦ (1, r)) (fun s ↦ (1, s))
    have hD : D.PosSemidef := hC.1.submatrix _
    have hEq : C = Matrix.single 1 1 (1 : ℂ) ⊗ₖ D := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [D, Matrix.single, hrow00, hcol00, hrow01, hcol01]
    rw [hEq]
    exact inSepCone_single (posSemidef_single_one 1) hD
  · have ha_pos : 0 < a := lt_of_le_of_ne ha11_nn.1 (Ne.symm ha0)
    have ha_c_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
    set b : ℂ := C (0, 1) (1, 1)
    have hb_conj : C (1, 1) (0, 1) = star b := by
      simpa [b, conjTranspose_apply] using
        (congrFun (congrFun hC.1.isHermitian.eq (1, 1)) (0, 1)).symm
    let v₁ : Vec2 := ![(a : ℂ), star b]
    let X₁ : Op2 := ((a⁻¹ : ℝ) : ℂ) • vecMulVec v₁ (star v₁)
    have hX₁ : X₁.PosSemidef :=
      (posSemidef_vecMulVec_self_star v₁).smul
        (Complex.zero_le_real.mpr (inv_nonneg.mpr ha_pos.le))
    let S : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := fun p s ↦
      if p = (0, 1) then (if s = 1 then -(b / (a : ℂ)) else 0)
      else if p.1 = 1 then (if p.2 = s then 1 else 0)
      else 0
    let Y₂ : Op2 := Sᴴ * C * S
    have hY₂ : Y₂.PosSemidef := hC.1.conjTranspose_mul_mul_same S
    have hE11 : (Matrix.single 1 1 (1 : ℂ) : Op2).PosSemidef := posSemidef_single_one 1
    have hEq : C = X₁ ⊗ₖ Matrix.single 1 1 (1 : ℂ) + Matrix.single 1 1 (1 : ℂ) ⊗ₖ Y₂ := by
      have hY₂_apply : ∀ r s : Fin 2, Y₂ r s =
          ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, star (S p r) * C p q * S q s := by
        intro r s
        simp only [Y₂, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
        simp [X₁, hY₂_apply, S, v₁, Matrix.single, vecMulVec,
          Fintype.sum_prod_type, Fin.sum_univ_two, hrow00, hcol00, hb10, hb10', ha_eq, hb_conj, b] <;>
        field_simp [ha_c_ne]
      ring
    rw [hEq]
    exact inSepCone_add (inSepCone_single hX₁ hE11) (inSepCone_single hE11 hY₂)

def rotMat (x : Vec2) : Op2 :=
  !![x 0, -star (x 1); x 1, star (x 0)]

def normSqVec2 (x : Vec2) : ℝ :=
  (x 0).re ^ 2 + (x 0).im ^ 2 + (x 1).re ^ 2 + (x 1).im ^ 2

lemma normSqVec2_pos {x : Vec2} (hx : x ≠ 0) : 0 < normSqVec2 x := by
  by_contra hle
  push Not at hle
  let r0 : ℝ := (x 0).re
  let i0 : ℝ := (x 0).im
  let r1 : ℝ := (x 1).re
  let i1 : ℝ := (x 1).im
  have hsum : r0 ^ 2 + i0 ^ 2 + r1 ^ 2 + i1 ^ 2 ≤ 0 := hle
  have h0r : r0 = 0 := by nlinarith [sq_nonneg r0, sq_nonneg i0, sq_nonneg r1, sq_nonneg i1]
  have h0i : i0 = 0 := by nlinarith [sq_nonneg r0, sq_nonneg i0, sq_nonneg r1, sq_nonneg i1]
  have h1r : r1 = 0 := by nlinarith [sq_nonneg r0, sq_nonneg i0, sq_nonneg r1, sq_nonneg i1]
  have h1i : i1 = 0 := by nlinarith [sq_nonneg r0, sq_nonneg i0, sq_nonneg r1, sq_nonneg i1]
  apply hx
  ext i
  fin_cases i
  · exact Complex.ext h0r h0i
  · exact Complex.ext h1r h1i

lemma star_mul_self_eq_re_sq_add_im_sq (z : ℂ) :
    star z * z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [pow_two]
  ring

lemma mul_star_eq_re_sq_add_im_sq (z : ℂ) :
    z * star z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, star_mul_self_eq_re_sq_add_im_sq]

lemma rotMat_inv_mul_conjTranspose {x : Vec2} (hx : x ≠ 0) :
    (((normSqVec2 x)⁻¹ : ℝ) : ℂ) • rotMat x * (rotMat x)ᴴ = 1 := by
  have hpos : 0 < normSqVec2 x := normSqVec2_pos hx
  have hne : ((normSqVec2 x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hx0 : x 0 * star (x 0) = (((x 0).re ^ 2 + (x 0).im ^ 2 : ℝ) : ℂ) :=
    mul_star_eq_re_sq_add_im_sq (x 0)
  have hx0' : star (x 0) * x 0 = (((x 0).re ^ 2 + (x 0).im ^ 2 : ℝ) : ℂ) :=
    star_mul_self_eq_re_sq_add_im_sq (x 0)
  have hx1 : x 1 * star (x 1) = (((x 1).re ^ 2 + (x 1).im ^ 2 : ℝ) : ℂ) :=
    mul_star_eq_re_sq_add_im_sq (x 1)
  have hx1' : star (x 1) * x 1 = (((x 1).re ^ 2 + (x 1).im ^ 2 : ℝ) : ℂ) :=
    star_mul_self_eq_re_sq_add_im_sq (x 1)
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [rotMat, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.zero_eta, conjTranspose_apply, of_apply, cons_val_zero,
      cons_val_one, star_neg, star_star, one_apply_eq, smul_eq_mul, mul_neg]
    calc (((normSqVec2 x)⁻¹ : ℝ) : ℂ) * x 0 * star (x 0) +
          -(-((((normSqVec2 x)⁻¹ : ℝ) : ℂ) * star (x 1)) * x 1)
        = (((normSqVec2 x)⁻¹ : ℝ) : ℂ) * (x 0 * star (x 0) + star (x 1) * x 1) := by ring
      _ = 1 := by
          rw [hx0, hx1']
          simp only [normSqVec2] at hne ⊢
          push_cast at hne ⊢
          field_simp [hne]
          ring
  · simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [rotMat, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp only [rotMat, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.mk_one, conjTranspose_apply, of_apply, cons_val_zero,
      cons_val_one, star_star, one_apply_eq, smul_eq_mul]
    calc (((normSqVec2 x)⁻¹ : ℝ) : ℂ) * x 1 * star (x 1) +
          (((normSqVec2 x)⁻¹ : ℝ) : ℂ) * star (x 0) * x 0
        = (((normSqVec2 x)⁻¹ : ℝ) : ℂ) * (star (x 0) * x 0 + x 1 * star (x 1)) := by ring
      _ = 1 := by
          rw [hx0', hx1]
          simp only [normSqVec2] at hne ⊢
          push_cast at hne ⊢
          field_simp [hne]
          ring

lemma inSepCone_of_isPPT2_of_prod_ker {C : Op22} (hC : IsPPT2 C)
    {x y : Vec2} (hx : x ≠ 0) (hy : y ≠ 0) (hker : C *ᵥ prodVec x y = 0) :
    InSepCone C := by
  let P : Op2 := (rotMat x)ᴴ
  let Q : Op2 := (rotMat y)ᴴ
  let P' : Op2 := (((normSqVec2 x)⁻¹ : ℝ) : ℂ) • rotMat x
  let Q' : Op2 := (((normSqVec2 y)⁻¹ : ℝ) : ℂ) • rotMat y
  have hP : P' * P = 1 := rotMat_inv_mul_conjTranspose hx
  have hQ : Q' * Q = 1 := rotMat_inv_mul_conjTranspose hy
  let C' : Op22 := (P ⊗ₖ Q) * C * (P ⊗ₖ Q)ᴴ
  have hC' : IsPPT2 C' := isPPT2_kronecker_conj P Q hC
  have h00 : C' (0, 0) (0, 0) = 0 := by
    have hdot : star (prodVec x y) ⬝ᵥ (C *ᵥ prodVec x y) = 0 := by simp [hker]
    have hEq : C' (0, 0) (0, 0) = star (prodVec x y) ⬝ᵥ (C *ᵥ prodVec x y) := by
      simp only [C', P, Q, rotMat, prodVec, Matrix.mul_apply, dotProduct, mulVec,
        conjTranspose_apply, kronecker_apply, Fintype.sum_prod_type, Fin.sum_univ_two, of_apply,
        cons_val_zero, cons_val_one, star_mul', star_star, Pi.star_apply]
      ring
    rw [hEq, hdot]
  exact inSepCone_of_kronecker_conj hP hQ (inSepCone_of_isPPT2_of_zero_topLeft hC' h00)

/-! ## Section 3: Quadratic Roots in `ℂ`, Rank-1 `2 × 2` Factorization, and `≥ 2` Kernel Vectors -/

lemma complex_exists_sq_eq (w : ℂ) : ∃ d : ℂ, d * d = w := by
  let x : ℝ := w.re
  let y : ℝ := w.im
  let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  have hr_sq : r ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hx_le_r : |x| ≤ r := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y])
  have hrx_pos : 0 ≤ (r + x) / 2 := by linarith [(abs_le.mp hx_le_r).1]
  have hrmx_pos : 0 ≤ (r - x) / 2 := by linarith [(abs_le.mp hx_le_r).2]
  let u : ℝ := Real.sqrt ((r + x) / 2)
  let v₀ : ℝ := Real.sqrt ((r - x) / 2)
  let v : ℝ := if 0 ≤ y then v₀ else -v₀
  have hu_sq : u ^ 2 = (r + x) / 2 := Real.sq_sqrt hrx_pos
  have hv₀_sq : v₀ ^ 2 = (r - x) / 2 := Real.sq_sqrt hrmx_pos
  have hv_sq : v ^ 2 = (r - x) / 2 := by
    by_cases hy : 0 ≤ y <;> simp [v, hy, hv₀_sq]
  have huv : 2 * (u * v) = y := by
    have huv₀ : u * v₀ = |y| / 2 := by
      have hmul : u * v₀ = Real.sqrt (((r + x) / 2) * ((r - x) / 2)) :=
        (Real.sqrt_mul hrx_pos _).symm
      have hprod : ((r + x) / 2) * ((r - x) / 2) = (y / 2) ^ 2 := by
        nlinarith [hr_sq]
      rw [hmul, hprod, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    by_cases hy : 0 ≤ y
    · simp only [v, hy, ↓reduceIte]
      rw [huv₀, abs_of_nonneg hy]
      ring
    · simp only [v, hy, ↓reduceIte]
      push Not at hy
      rw [mul_neg, huv₀, abs_of_neg hy]
      ring
  refine ⟨⟨u, v⟩, ?_⟩
  apply Complex.ext
  · simp only [Complex.mul_re]
    nlinarith [hu_sq, hv_sq]
  · simp only [Complex.mul_im]
    linarith [huv]

lemma complex_exists_quad_root {a b c : ℂ} (ha : a ≠ 0) :
    ∃ z : ℂ, a * (z * z) + b * z + c = 0 := by
  obtain ⟨d, hd⟩ := complex_exists_sq_eq (b * b - 4 * a * c)
  refine ⟨(-b + d) / (2 * a), ?_⟩
  have h2a : (2 : ℂ) * a ≠ 0 := mul_ne_zero two_ne_zero ha
  field_simp [ha, h2a]
  have hkey : (-b + d) * (-b + d + b * 2) + a * 2 ^ 2 * c = d * d - (b * b - 4 * a * c) := by
    ring
  rw [hkey, hd, sub_self]
  ring

lemma vec2_one_zero_ne_zero : (![(1 : ℂ), 0] : Vec2) ≠ 0 := by
  intro h
  have h0 : (![(1 : ℂ), 0] : Vec2) 0 = 0 := congrFun h 0
  exact one_ne_zero h0

lemma vec2_zero_one_ne_zero : (![(0 : ℂ), 1] : Vec2) ≠ 0 := by
  intro h
  have h1 : (![(0 : ℂ), 1] : Vec2) 1 = 0 := congrFun h 1
  exact one_ne_zero h1

lemma factor_rank_one_2x2 {W : Op2} (hW : W ≠ 0)
    (hdet : W 0 0 * W 1 1 - W 0 1 * W 1 0 = 0) :
    ∃ x y : Vec2, x ≠ 0 ∧ y ≠ 0 ∧ ∀ i j, W i j = x i * y j := by
  by_cases h00 : W 0 0 ≠ 0
  · refine ⟨![W 0 0, W 1 0], ![(1 : ℂ), W 0 1 / W 0 0], ?_, ?_, ?_⟩
    · intro h
      have h0 : (![W 0 0, W 1 0] : Vec2) 0 = 0 := congrFun h 0
      exact h00 h0
    · intro h
      have h0 : (![(1 : ℂ), W 0 1 / W 0 0] : Vec2) 0 = 0 := congrFun h 0
      exact one_ne_zero h0
    · intro i j
      fin_cases i <;> fin_cases j <;> simp
      · exact (mul_div_cancel₀ _ h00).symm
      · field_simp [h00]
        linear_combination hdet
  · push Not at h00
    by_cases h10 : W 1 0 ≠ 0
    · have h01 : W 0 1 = 0 := by
        have : W 0 1 * W 1 0 = 0 := by linear_combination -hdet + W 1 1 * h00
        exact (mul_eq_zero.mp this).resolve_right h10
      refine ⟨![(0 : ℂ), W 1 0], ![(1 : ℂ), W 1 1 / W 1 0], ?_, ?_, ?_⟩
      · intro h
        have h1 : (![(0 : ℂ), W 1 0] : Vec2) 1 = 0 := congrFun h 1
        exact h10 h1
      · intro h
        have h0 : (![(1 : ℂ), W 1 1 / W 1 0] : Vec2) 0 = 0 := congrFun h 0
        exact one_ne_zero h0
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [h00, h01]
        exact (mul_div_cancel₀ _ h10).symm
    · push Not at h10
      refine ⟨![W 0 1, W 1 1], ![(0 : ℂ), 1], ?_, vec2_zero_one_ne_zero, ?_⟩
      · intro h
        have h01 : W 0 1 = 0 := congrFun h 0
        have h11 : W 1 1 = 0 := congrFun h 1
        apply hW
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h00, h10, h01, h11]
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [h00, h10]

lemma inSepCone_of_isPPT2_of_det_ker_zero {C : Op22} (hC : IsPPT2 C)
    {w : Vec22} (hw : w ≠ 0) (hker : C *ᵥ w = 0)
    (hdet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) = 0) : InSepCone C := by
  have hMne : matOfVec w ≠ 0 := by
    intro h
    apply hw
    ext ⟨i, j⟩
    exact congrFun (congrFun h i) j
  obtain ⟨x, y, hx, hy, hfac⟩ := factor_rank_one_2x2 hMne hdet
  have hpeq : prodVec x y = w := by
    ext ⟨i, j⟩
    exact (hfac i j).symm
  rw [← hpeq] at hker
  exact inSepCone_of_isPPT2_of_prod_ker hC hx hy hker

lemma inSepCone_of_isPPT2_of_two_ker {C : Op22} (hC : IsPPT2 C)
    {u v : Vec22} (hu : u ≠ 0) (huv : ∀ c : ℂ, v ≠ c • u)
    (hku : C *ᵥ u = 0) (hkv : C *ᵥ v = 0) : InSepCone C := by
  set a : ℂ := u (0, 0) * u (1, 1) - u (0, 1) * u (1, 0)
  by_cases ha : a = 0
  · exact inSepCone_of_isPPT2_of_det_ker_zero hC hu hku ha
  · let b : ℂ := u (0, 0) * v (1, 1) + v (0, 0) * u (1, 1) -
      u (0, 1) * v (1, 0) - v (0, 1) * u (1, 0)
    let c : ℂ := v (0, 0) * v (1, 1) - v (0, 1) * v (1, 0)
    obtain ⟨z, hz⟩ := complex_exists_quad_root (b := b) (c := c) ha
    let w : Vec22 := z • u + v
    have hw_ne : w ≠ 0 := by
      intro hw0
      have : v = (-z) • u := by
        ext p
        have hp : z * u p + v p = 0 := congrFun hw0 p
        calc v p = -z * u p := by linear_combination hp
          _ = ((-z) • u) p := rfl
      exact huv (-z) this
    have hkw : C *ᵥ w = 0 := by
      simp [w, mulVec_add, mulVec_smul, hku, hkv]
    have hdetw : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) = 0 := by
      calc w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0)
          = a * (z * z) + b * z + c := by
            simp only [w, a, b, c, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            ring
        _ = 0 := hz
    exact inSepCone_of_isPPT2_of_det_ker_zero hC hw_ne hkw hdetw

/-! ## Section 4: Spectral Range Solver and Cauchy–Schwarz Rank-1 Subtraction -/

lemma exists_mulVec_of_ker_orth {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.IsHermitian) {v : n → ℂ}
    (hv : ∀ x, M *ᵥ x = 0 → star x ⬝ᵥ v = 0) : ∃ u, M *ᵥ u = v := by
  let U : Matrix n n ℂ := (hM.eigenvectorUnitary : Matrix n n ℂ)
  let Ustar : Matrix n n ℂ := (star hM.eigenvectorUnitary : Matrix n n ℂ)
  let d : n → ℝ := hM.eigenvalues
  let w : n → ℂ := Ustar *ᵥ v
  let z : n → ℂ := fun i ↦ if d i = 0 then 0 else ((d i : ℂ))⁻¹ * w i
  have hU_star_mul : Ustar * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hU_mul_star : U * Ustar = 1 := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hUstar_eq : Ustar = Uᴴ := rfl
  have hDz : diagonal (RCLike.ofReal ∘ d) *ᵥ z = w := by
    ext i
    simp only [mulVec_diagonal, Function.comp_apply, z]
    change (d i : ℂ) * (if d i = 0 then 0 else ((d i : ℂ))⁻¹ * w i) = w i
    by_cases hdi : d i = 0
    · simp only [hdi, ↓reduceIte, mul_zero]
      have heig : M *ᵥ (U *ᵥ Pi.single i 1) = 0 := by
        have h1 : U *ᵥ Pi.single i 1 = ⇑(hM.eigenvectorBasis i) :=
          hM.eigenvectorUnitary_mulVec i
        rw [h1, hM.mulVec_eigenvectorBasis i]
        change (d i) • ⇑(hM.eigenvectorBasis i) = 0
        rw [hdi, zero_smul]
      have horth : star (U *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ v = 0 := hv _ heig
      have hw_i : w i = star (U *ᵥ Pi.single i (1 : ℂ)) ⬝ᵥ v := by
        rw [star_mulVec, ← dotProduct_mulVec, ← hUstar_eq]
        simp [w]
      exact (hw_i.trans horth).symm
    · simp only [hdi, ↓reduceIte]
      exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hdi) (w i)
  refine ⟨U *ᵥ z, ?_⟩
  have hspec : M = U * diagonal (RCLike.ofReal ∘ d) * Ustar := by
    simpa [U, Ustar, Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
  calc M *ᵥ (U *ᵥ z)
      = (U * diagonal (RCLike.ofReal ∘ d) * Ustar) *ᵥ (U *ᵥ z) := by rw [hspec]
    _ = U *ᵥ (diagonal (RCLike.ofReal ∘ d) *ᵥ ((Ustar * U) *ᵥ z)) := by
        simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = U *ᵥ w := by rw [hU_star_mul, one_mulVec, hDz]
    _ = (U * Ustar) *ᵥ v := by simp only [w, mulVec_mulVec]
    _ = v := by rw [hU_mul_star, one_mulVec]

lemma rankOne_sub_step {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} (hM : M.PosSemidef) {u v : n → ℂ} (huv : M *ᵥ u = v) (hv : v ≠ 0) :
    0 < (star u ⬝ᵥ v).re ∧
      ∀ t : ℝ, 0 ≤ t → t ≤ ((star u ⬝ᵥ v).re)⁻¹ →
        (M - (t : ℂ) • vecMulVec v (star v)).PosSemidef ∧
        (∀ x, M *ᵥ x = 0 → (M - (t : ℂ) • vecMulVec v (star v)) *ᵥ x = 0) ∧
        (t = ((star u ⬝ᵥ v).re)⁻¹ → (M - (t : ℂ) • vecMulVec v (star v)) *ᵥ u = 0) := by
  have hnn : 0 ≤ star u ⬝ᵥ (M *ᵥ u) := hM.dotProduct_mulVec_nonneg u
  rw [huv] at hnn
  obtain ⟨hs_nonneg, hs_im⟩ := Complex.nonneg_iff.mp hnn
  set s : ℝ := (star u ⬝ᵥ v).re
  have hs_eq : star u ⬝ᵥ v = (s : ℂ) := Complex.ext rfl hs_im.symm
  have hs_pos : 0 < s := by
    refine lt_of_le_of_ne hs_nonneg fun hs0 ↦ ?_
    have hzero : star u ⬝ᵥ (M *ᵥ u) = 0 := by rw [huv, hs_eq, ← hs0]; simp
    exact hv (huv.symm.trans (hM.dotProduct_mulVec_zero_iff.mp hzero))
  refine ⟨hs_pos, fun t ht0 htle ↦ ⟨?_, ?_, ?_⟩⟩
  · have hHerm : (M - (t : ℂ) • vecMulVec v (star v)).IsHermitian := by
      have hvH : ((t : ℂ) • vecMulVec v (star v)).PosSemidef :=
        (posSemidef_vecMulVec_self_star v).smul (Complex.zero_le_real.mpr ht0)
      simpa [IsHermitian, conjTranspose_sub] using
        congrArg₂ (· - ·) hM.isHermitian.eq hvH.isHermitian.eq
    refine PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
    let α : ℂ := star u ⬝ᵥ (M *ᵥ x)
    have hα_alt : star v ⬝ᵥ x = α := by
      rw [← huv, star_mulVec, ← dotProduct_mulVec, hM.isHermitian.eq]
    have hα_star : star x ⬝ᵥ v = star α := by
      rw [← hα_alt, ← star_dotProduct_star, star_star]
    have hvmv : star x ⬝ᵥ ((vecMulVec v (star v)) *ᵥ x) = star α * α := by
      have : vecMulVec v (star v) *ᵥ x = (star v ⬝ᵥ x) • v := by
        ext i
        simp only [vecMulVec_apply, mulVec, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, dotProduct_smul, smul_eq_mul, hα_alt, hα_star, mul_comm]
    have hxMx_nn := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)
    set mx : ℝ := (star x ⬝ᵥ (M *ᵥ x)).re
    have hxMx_eq : star x ⬝ᵥ (M *ᵥ x) = (mx : ℂ) :=
      Complex.ext rfl hxMx_nn.2.symm
    have hα_sq_eq : star α * α = ((α.re ^ 2 + α.im ^ 2 : ℝ) : ℂ) :=
      star_mul_self_eq_re_sq_add_im_sq α
    have hα_sq_eq' : α * star α = ((α.re ^ 2 + α.im ^ 2 : ℝ) : ℂ) :=
      mul_star_eq_re_sq_add_im_sq α
    have hcs_vec := Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg ((s : ℂ) • x - α • u))
    have hcs_expand :
        star ((s : ℂ) • x - α • u) ⬝ᵥ (M *ᵥ ((s : ℂ) • x - α • u)) =
          ((s ^ 2 * mx - s * (α.re ^ 2 + α.im ^ 2) : ℝ) : ℂ) := by
      have hxu : star x ⬝ᵥ (M *ᵥ u) = star α := by
        simpa [huv] using hα_star
      have hs_star : star (s : ℂ) = (s : ℂ) := by simp
      calc star ((s : ℂ) • x - α • u) ⬝ᵥ (M *ᵥ ((s : ℂ) • x - α • u))
          = ((s : ℂ) * (s : ℂ)) * (star x ⬝ᵥ (M *ᵥ x)) - (s : ℂ) * (α * star α) -
              (s : ℂ) * (star α * α) + (star α * α) * (star u ⬝ᵥ (M *ᵥ u)) := by
            simp only [mulVec_sub, mulVec_smul, star_sub, star_smul, hs_star, dotProduct_sub,
              sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
            rw [hxu, show star u ⬝ᵥ (M *ᵥ x) = α from rfl]
            ring
        _ = ((s : ℂ) * (s : ℂ)) * (mx : ℂ) -
              (s : ℂ) * ((α.re ^ 2 + α.im ^ 2 : ℝ) : ℂ) := by
            rw [huv, hs_eq, hxMx_eq, hα_sq_eq, hα_sq_eq']
            ring
        _ = ((s ^ 2 * mx - s * (α.re ^ 2 + α.im ^ 2) : ℝ) : ℂ) := by
            push_cast
            ring
    have hcs_re : α.re ^ 2 + α.im ^ 2 ≤ s * mx := by
      have h0 : 0 ≤ s ^ 2 * mx - s * (α.re ^ 2 + α.im ^ 2) := by
        have := hcs_vec.1
        rwa [hcs_expand, Complex.ofReal_re] at this
      nlinarith [hs_pos]
    have ht_bound : t * (α.re ^ 2 + α.im ^ 2) ≤ mx := by
      have h1 : t * (α.re ^ 2 + α.im ^ 2) ≤ s⁻¹ * (α.re ^ 2 + α.im ^ 2) :=
        mul_le_mul_of_nonneg_right htle (by positivity)
      have h2 : s⁻¹ * (α.re ^ 2 + α.im ^ 2) ≤ s⁻¹ * (s * mx) :=
        mul_le_mul_of_nonneg_left hcs_re (inv_nonneg.mpr hs_pos.le)
      rw [inv_mul_cancel_left₀ hs_pos.ne'] at h2
      exact h1.trans h2
    have hsub_eq :
        star x ⬝ᵥ ((M - (t : ℂ) • vecMulVec v (star v)) *ᵥ x) =
          ((mx - t * (α.re ^ 2 + α.im ^ 2) : ℝ) : ℂ) := by
      rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul,
        hvmv, hxMx_eq, hα_sq_eq]
      push_cast
      ring
    rw [hsub_eq]
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr ht_bound)
  · intro x hx
    have hvx : star v ⬝ᵥ x = 0 := by
      rw [← huv, star_mulVec, ← dotProduct_mulVec, hM.isHermitian.eq, hx, dotProduct_zero]
    have hvmv0 : vecMulVec v (star v) *ᵥ x = 0 := by
      have : vecMulVec v (star v) *ᵥ x = (star v ⬝ᵥ x) • v := by
        ext i
        simp only [vecMulVec_apply, mulVec, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hvx, zero_smul]
    simp [sub_mulVec, smul_mulVec, hx, hvmv0]
  · intro ht_eq
    have hvu : star v ⬝ᵥ u = (s : ℂ) := by
      have : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
        rw [← star_dotProduct_star, star_star]
      rw [this, hs_eq, Complex.star_def, Complex.conj_ofReal]
    have hvmvu : vecMulVec v (star v) *ᵥ u = (s : ℂ) • v := by
      ext i
      have : (vecMulVec v (star v) *ᵥ u) i = (star v ⬝ᵥ u) * v i := by
        simp only [vecMulVec_apply, mulVec, dotProduct, Pi.star_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hvu, Pi.smul_apply, smul_eq_mul]
    rw [sub_mulVec, smul_mulVec, huv, hvmvu, ht_eq, smul_smul]
    have hinv : ((s⁻¹ : ℝ) : ℂ) * (s : ℂ) = 1 := by
      push_cast
      exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    rw [hinv, one_smul, sub_self]

lemma prod_rankOne_eq_vecMulVec (a b : Vec2) :
    vecMulVec a (star a) ⊗ₖ vecMulVec b (star b) =
      vecMulVec (prodVec a b) (star (prodVec a b)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [kronecker_apply, vecMulVec_apply, prodVec, Pi.star_apply, star_mul']
  ring

lemma partialTransposeRight2_prod_rankOne (a b : Vec2) :
    partialTransposeRight2 (vecMulVec (prodVec a b) (star (prodVec a b))) =
      vecMulVec (prodVec a (star b)) (star (prodVec a (star b))) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [partialTransposeRight2, vecMulVec_apply, prodVec, Pi.star_apply, star_mul', star_star]
  ring

lemma prodVec_ne_zero {a b : Vec2} (ha : a ≠ 0) (hb : b ≠ 0) : prodVec a b ≠ 0 := by
  have ha_ex : ∃ i, a i ≠ 0 := by
    by_contra h
    push Not at h
    exact ha (funext h)
  have hb_ex : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    exact hb (funext h)
  obtain ⟨i, hi⟩ := ha_ex
  obtain ⟨j, hj⟩ := hb_ex
  intro h0
  exact mul_ne_zero hi hj (congrFun h0 (i, j))

/-! ## Section 5: Swap-Conjugation Symmetry & Singlet `(1, 1)` Dual-Kernel Reduction -/

lemma kronecker_mulVec_vecOfMat (A B M : Op2) :
    (A ⊗ₖ B) *ᵥ vecOfMat M = vecOfMat (A * M * Bᵀ) := by
  ext ⟨i, j⟩
  simp only [mulVec, dotProduct, kronecker_apply, vecOfMat, Matrix.mul_apply, transpose_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

lemma singlet_congruence_mat (G : Op2) :
    G * singletMat * Gᵀ = (G 0 0 * G 1 1 - G 0 1 * G 1 0) • singletMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [singletMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma singlet_swap_right {C : Op22} (hSing : C *ᵥ singletVec = 0) (p q : Fin 2 × Fin 2) :
    C p (q.2, q.1) = C p q := by
  have hp : C p (0, 1) + -C p (1, 0) = 0 := by
    have h0 := congrFun hSing p
    simpa [mulVec, dotProduct, singletVec, vecOfMat, singletMat,
      Fintype.sum_prod_type, Fin.sum_univ_two] using h0
  have h12 : C p (0, 1) = C p (1, 0) := by linear_combination hp
  rcases q with ⟨q₁, q₂⟩
  fin_cases q₁ <;> fin_cases q₂ <;> simp [h12]

lemma singlet_swap_both {C : Op22} (hHerm : C.IsHermitian) (hSing : C *ᵥ singletVec = 0)
    (p q : Fin 2 × Fin 2) :
    C (p.2, p.1) (q.2, q.1) = C p q := by
  have h1 : C (p.2, p.1) (q.2, q.1) = C (p.2, p.1) q := singlet_swap_right hSing (p.2, p.1) q
  have h2 : C (p.2, p.1) q = star (C q (p.2, p.1)) := by
    simpa [conjTranspose_apply] using (congrFun (congrFun hHerm.eq (p.2, p.1)) q).symm
  have h3 : C q (p.2, p.1) = C q p := singlet_swap_right hSing q p
  have h4 : star (C q p) = C p q := by
    simpa [conjTranspose_apply] using congrFun (congrFun hHerm.eq p) q
  rw [h1, h2, h3, h4]

lemma singlet_pt_swap_star_ker {C : Op22} (hHerm : C.IsHermitian) (hSing : C *ᵥ singletVec = 0)
    {ψ : Vec22} (hψ : partialTransposeRight2 C *ᵥ ψ = 0) :
    partialTransposeRight2 C *ᵥ swapVec (star ψ) = 0 := by
  have hEntry : ∀ p q : Fin 2 × Fin 2,
      partialTransposeRight2 C p (q.2, q.1) = star (partialTransposeRight2 C (p.2, p.1) q) := by
    intro p q
    simp only [partialTransposeRight2]
    have hh : star (C (p.2, q.2) (q.1, p.1)) = C (q.1, p.1) (p.2, q.2) := by
      simpa [conjTranspose_apply] using
        congrFun (congrFun hHerm.eq (q.1, p.1)) (p.2, q.2)
    rw [hh]
    exact (singlet_swap_both hHerm hSing (p.1, q.1) (q.2, p.2)).symm
  ext p
  have h0 : star ((partialTransposeRight2 C *ᵥ ψ) (p.2, p.1)) = 0 := by simp [hψ]
  calc (partialTransposeRight2 C *ᵥ swapVec (star ψ)) p
      = ∑ q : Fin 2 × Fin 2, partialTransposeRight2 C p (q.2, q.1) * star (ψ q) := by
          simp only [mulVec, dotProduct, swapVec, Pi.star_apply, Fintype.sum_prod_type,
            Fin.sum_univ_two]
          ring
    _ = star ((partialTransposeRight2 C *ᵥ ψ) (p.2, p.1)) := by
          simp only [hEntry, mulVec, dotProduct, star_sum, star_mul']
    _ = 0 := h0

def inv2x2 (M : Op2) : Op2 :=
  ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹) • !![M 1 1, -M 0 1; -M 1 0, M 0 0]

lemma inv2x2_mul {M : Op2} (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) :
    inv2x2 M * M = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [inv2x2, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, of_apply, cons_val_zero, cons_val_one, smul_eq_mul, one_apply_eq, ne_eq,
      Fin.isValue, zero_ne_one, not_false_eq_true, one_ne_zero, one_apply_ne]
  · calc (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 1 1 * M 0 0 +
          (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 0 1 * M 1 0
        = (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
      _ = 1 := inv_mul_cancel₀ hdet
  · ring
  · ring
  · calc (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 1 0 * M 0 1 +
          (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 0 0 * M 1 1
        = (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * (M 0 0 * M 1 1 - M 0 1 * M 1 0) := by ring
      _ = 1 := inv_mul_cancel₀ hdet

lemma mul_inv2x2 {M : Op2} (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) :
    M * inv2x2 M = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [inv2x2, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, Fin.zero_eta,
      Fin.mk_one, of_apply, cons_val_zero, cons_val_one, smul_eq_mul, one_apply_eq, ne_eq,
      Fin.isValue, zero_ne_one, not_false_eq_true, one_ne_zero, one_apply_ne]
  · calc M 0 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 1 1) +
          M 0 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 1 0)
        = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet
  · ring
  · ring
  · calc M 1 0 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * -M 0 1) +
          M 1 1 * ((M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ * M 0 0)
        = (M 0 0 * M 1 1 - M 0 1 * M 1 0) * (M 0 0 * M 1 1 - M 0 1 * M 1 0)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hdet

/-- Given a `2 × 2` Hermitian matrix `H` whose vectorization lies in `ker (partialTransposeRight2 C)`
for a PPT matrix `C` satisfying `C *ᵥ singletVec = 0`, either `C ∈ InSepCone` directly (the positive
definite diagonal congruence forces `C₂ (0,0) (0,0) = 0`) or there exists `a ≠ 0` with
`star (vecOfMat H) ⬝ᵥ prodVec a (star a) = 0`. -/
lemma singlet_hermitian_pt_ker_or_isotropic {C : Op22} (hC : IsPPT2 C)
    (hSing : C *ᵥ singletVec = 0) {H : Op2} (hH_herm : H.IsHermitian)
    (hH_ker : partialTransposeRight2 C *ᵥ vecOfMat H = 0) :
    InSepCone C ∨ ∃ a : Vec2, a ≠ 0 ∧ star (vecOfMat H) ⬝ᵥ prodVec a (star a) = 0 := by
  have hQuad : ∀ a : Vec2, star (vecOfMat H) ⬝ᵥ prodVec a (star a) = star a ⬝ᵥ (H *ᵥ a) := by
    intro a
    have hH_sym : ∀ i j, star (H i j) = H j i := fun i j ↦ by
      simpa [conjTranspose_apply] using congrFun (congrFun hH_herm.eq j) i
    simp only [dotProduct, mulVec, vecOfMat, prodVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.star_apply, hH_sym]
    ring
  by_cases h00 : H 0 0 = 0
  · right
    refine ⟨![(1 : ℂ), 0], vec2_one_zero_ne_zero, ?_⟩
    rw [hQuad]
    simp [dotProduct, mulVec, Fin.sum_univ_two, h00]
  · have h00_im : (H 0 0).im = 0 := by
      have hh : star (H 0 0) = H 0 0 := by
        simpa [conjTranspose_apply] using congrFun (congrFun hH_herm.eq 0) 0
      have him := congrArg Complex.im hh
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    have h11_im : (H 1 1).im = 0 := by
      have hh : star (H 1 1) = H 1 1 := by
        simpa [conjTranspose_apply] using congrFun (congrFun hH_herm.eq 1) 1
      have him := congrArg Complex.im hh
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    set sgn : ℝ := if 0 < (H 0 0).re then 1 else -1
    have hsgn_ne : sgn ≠ 0 := by
      by_cases hp : 0 < (H 0 0).re <;> simp [sgn, hp]
    let H' : Op2 := (sgn : ℂ) • H
    have h00_re_ne : (H 0 0).re ≠ 0 := fun hr ↦ h00 (Complex.ext hr h00_im)
    set h₀ : ℝ := (H' 0 0).re
    have hh₀_pos : 0 < h₀ := by
      by_cases hp : 0 < (H 0 0).re
      · simp [h₀, H', sgn, hp]
      · have hneg : (H 0 0).re < 0 := lt_of_le_of_ne (not_lt.mp hp) h00_re_ne
        simp [h₀, H', sgn, hp]
        linarith
    have hH'_herm : H'.IsHermitian := by
      ext i j
      have hij : star (H j i) = H i j := by
        simpa [conjTranspose_apply] using congrFun (congrFun hH_herm.eq i) j
      have hsgn_star : star (sgn : ℂ) = (sgn : ℂ) := by simp
      simp [H', conjTranspose_apply, star_mul', hsgn_star, hij, mul_comm]
    have hH'00 : H' 0 0 = (h₀ : ℂ) := by
      apply Complex.ext
      · rfl
      · simp [H', h00_im]
    set h₁₁ : ℝ := (H' 1 1).re
    have hH'11 : H' 1 1 = (h₁₁ : ℂ) := by
      apply Complex.ext
      · rfl
      · simp [H', h11_im]
    have hH'01 : H' 0 1 = star (H' 1 0) := by
      simpa [conjTranspose_apply] using (congrFun (congrFun hH'_herm.eq 0) 1).symm
    let α : ℂ := H' 1 0 / (h₀ : ℂ)
    let G : Op2 := !![1, 0; -α, 1]
    let Ginv : Op2 := !![1, 0; α, 1]
    have hGG : Ginv * G = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G, Ginv, Matrix.mul_apply, Fin.sum_univ_two]
    have hGG' : G * Ginv = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [G, Ginv, Matrix.mul_apply, Fin.sum_univ_two]
    let δ : ℝ := h₁₁ - ((H' 1 0).re ^ 2 + (H' 1 0).im ^ 2) / h₀
    have hh₀_c_ne : (h₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh₀_pos.ne'
    have hDiag : G * H' * Gᴴ = !![(h₀ : ℂ), 0; 0, (δ : ℂ)] := by
      have hh₀_star : star (h₀ : ℂ) = (h₀ : ℂ) := by simp
      have hsq : H' 1 0 * star (H' 1 0) = (((H' 1 0).re ^ 2 + (H' 1 0).im ^ 2 : ℝ) : ℂ) :=
        mul_star_eq_re_sq_add_im_sq (H' 1 0)
      ext i j
      fin_cases i <;> fin_cases j
      · simp [G, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two, hH'00]
      · simp only [G, α, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          conjTranspose_apply, of_apply, cons_val_zero, cons_val_one,
          star_one, star_neg, star_div₀, hh₀_star, hH'00, hH'01]
        field_simp [hh₀_c_ne]
        ring
      · simp only [G, α, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          conjTranspose_apply, of_apply, cons_val_zero, cons_val_one, star_zero,
          star_one, hH'00, hH'01]
        field_simp [hh₀_c_ne]
        ring
      · simp only [G, α, δ, Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one,
          conjTranspose_apply, of_apply, cons_val_zero, cons_val_one,
          star_one, star_neg, star_div₀, hh₀_star, hH'00, hH'11, hH'01]
        push_cast at hsq ⊢
        field_simp [hh₀_c_ne]
        rw [hsq]
        ring
    by_cases hδ : δ ≤ 0
    · right
      let r : ℝ := Real.sqrt (-δ / h₀)
      have hr_sq : r ^ 2 = -δ / h₀ :=
        Real.sq_sqrt (div_nonneg (by linarith) hh₀_pos.le)
      let a₂ : Vec2 := ![(r : ℂ), 1]
      let a : Vec2 := Gᴴ *ᵥ a₂
      have ha_ne : a ≠ 0 := by
        intro ha0
        have : a₂ = Ginvᴴ *ᵥ a := by
          simp only [a, mulVec_mulVec, ← conjTranspose_mul, hGG', conjTranspose_one, one_mulVec]
        rw [ha0, mulVec_zero] at this
        have h1 : a₂ 1 = 0 := congrFun this 1
        exact one_ne_zero h1
      refine ⟨a, ha_ne, ?_⟩
      rw [hQuad]
      have hH_from_H' : H = ((sgn⁻¹ : ℝ) : ℂ) • H' := by
        ext i j
        simp only [H', Matrix.smul_apply, smul_eq_mul]
        rw [← mul_assoc]
        have : ((sgn⁻¹ : ℝ) : ℂ) * (sgn : ℂ) = 1 := by
          push_cast; exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hsgn_ne)
        rw [this, one_mul]
      have hquad_a₂ : star a ⬝ᵥ (H' *ᵥ a) = 0 := by
        have h1 : star a ⬝ᵥ (H' *ᵥ a) = star a₂ ⬝ᵥ ((G * H' * Gᴴ) *ᵥ a₂) := by
          simp only [a, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_conjTranspose,
            Matrix.mul_assoc]
        have hr_star : star (r : ℂ) = (r : ℂ) := by simp
        rw [h1, hDiag]
        simp only [a₂, dotProduct, mulVec, Fin.sum_univ_two, of_apply, cons_val_zero, cons_val_one,
          Pi.star_apply, hr_star, star_one, zero_mul, add_zero, zero_add,
          mul_one, one_mul]
        have : (r : ℂ) * ((h₀ : ℂ) * (r : ℂ)) + (δ : ℂ) = ((h₀ * r ^ 2 + δ : ℝ) : ℂ) := by
          push_cast; ring
        rw [this, hr_sq, mul_div_cancel₀ _ hh₀_pos.ne', neg_add_cancel, Complex.ofReal_zero]
      rw [hH_from_H', smul_mulVec, dotProduct_smul, hquad_a₂, smul_zero]
    · left
      push Not at hδ
      let P : Op2 := Ginvᴴ
      let P' : Op2 := Gᴴ
      have hP'P : P' * P = 1 := by
        rw [← conjTranspose_mul, hGG, conjTranspose_one]
      let C₂ : Op22 := (P ⊗ₖ P) * C * (P ⊗ₖ P)ᴴ
      have hC₂ : IsPPT2 C₂ := isPPT2_kronecker_conj P P hC
      have hSing₂ : C₂ *ᵥ singletVec = 0 := by
        have hdetG : G 0 0 * G 1 1 - G 0 1 * G 1 0 = 1 := by simp [G]
        have hGs : (G ⊗ₖ G) *ᵥ singletVec = singletVec := by
          simpa [singletVec, hdetG] using kronecker_mulVec_vecOfMat G G singletMat |>.trans
            (congrArg vecOfMat (singlet_congruence_mat G))
        have hPh : (P ⊗ₖ P)ᴴ * (G ⊗ₖ G) = 1 := by
          rw [conjTranspose_kronecker, show Pᴴ = Ginv from conjTranspose_conjTranspose Ginv,
            ← mul_kronecker_mul, hGG, one_kronecker_one]
        have hPhs : (P ⊗ₖ P)ᴴ *ᵥ singletVec = singletVec := by
          calc (P ⊗ₖ P)ᴴ *ᵥ singletVec
              = (P ⊗ₖ P)ᴴ *ᵥ ((G ⊗ₖ G) *ᵥ singletVec) := by rw [hGs]
            _ = ((P ⊗ₖ P)ᴴ * (G ⊗ₖ G)) *ᵥ singletVec := by rw [mulVec_mulVec]
            _ = singletVec := by rw [hPh, one_mulVec]
        simp only [C₂, Matrix.mul_assoc, ← mulVec_mulVec, hPhs, hSing, mulVec_zero]
      have hDker : partialTransposeRight2 C₂ *ᵥ vecOfMat !![(h₀ : ℂ), 0; 0, (δ : ℂ)] = 0 := by
        have hpt₂ : partialTransposeRight2 C₂ =
            (P ⊗ₖ Pᴴᵀ) * partialTransposeRight2 C * (P ⊗ₖ Pᴴᵀ)ᴴ :=
          partialTransposeRight2_kronecker_conj P P C
        have hvecD : vecOfMat !![(h₀ : ℂ), 0; 0, (δ : ℂ)] =
            (G ⊗ₖ Gᴴᵀ) *ᵥ vecOfMat H' := by
          rw [← hDiag, kronecker_mulVec_vecOfMat]
          simp [transpose_transpose]
        have hinv_pt : (P ⊗ₖ Pᴴᵀ)ᴴ * (G ⊗ₖ Gᴴᵀ) = 1 := by
          have h2 : Pᴴᵀᴴ * Gᴴᵀ = 1 := by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [P, G, Ginv, Matrix.mul_apply, Fin.sum_univ_two]
          rw [conjTranspose_kronecker, ← mul_kronecker_mul, h2,
            show Pᴴ = Ginv from conjTranspose_conjTranspose Ginv,
            hGG, one_kronecker_one]
        have hH'_ker : partialTransposeRight2 C *ᵥ vecOfMat H' = 0 := by
          have : vecOfMat H' = (sgn : ℂ) • vecOfMat H := rfl
          rw [this, mulVec_smul, hH_ker, smul_zero]
        rw [hpt₂, hvecD]
        calc ((P ⊗ₖ Pᴴᵀ) * partialTransposeRight2 C * (P ⊗ₖ Pᴴᵀ)ᴴ) *ᵥ
              ((G ⊗ₖ Gᴴᵀ) *ᵥ vecOfMat H')
            = (P ⊗ₖ Pᴴᵀ) *ᵥ (partialTransposeRight2 C *ᵥ
                (((P ⊗ₖ Pᴴᵀ)ᴴ * (G ⊗ₖ Gᴴᵀ)) *ᵥ vecOfMat H')) := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
          _ = 0 := by rw [hinv_pt, one_mulVec, hH'_ker, mulVec_zero]
      have hRow00 : C₂ (0, 0) (0, 0) * (h₀ : ℂ) + C₂ (0, 1) (0, 1) * (δ : ℂ) = 0 := by
        have h0 := congrFun hDker (0, 0)
        have hswap01 : C₂ (0, 1) (1, 0) = C₂ (0, 1) (0, 1) := by
          simpa using singlet_swap_right hSing₂ (0, 1) (0, 1)
        simpa [mulVec, dotProduct, partialTransposeRight2, vecOfMat,
          Fintype.sum_prod_type, Fin.sum_univ_two, hswap01] using h0
      have ha00_nn := Complex.nonneg_iff.mp (hC₂.1.diag_nonneg (i := (0, 0)))
      have ha11_nn := Complex.nonneg_iff.mp (hC₂.1.diag_nonneg (i := (0, 1)))
      have hre0 : (C₂ (0, 0) (0, 0)).re * h₀ + (C₂ (0, 1) (0, 1)).re * δ = 0 := by
        have hre := congrArg Complex.re hRow00
        have hi0 : (C₂ (0, 0) (0, 0)).im = 0 := ha00_nn.2.symm
        have hi1 : (C₂ (0, 1) (0, 1)).im = 0 := ha11_nn.2.symm
        simpa [Complex.add_re, Complex.mul_re, hi0, hi1] using hre
      have hc2_00 : C₂ (0, 0) (0, 0) = 0 := by
        have hr0 : (C₂ (0, 0) (0, 0)).re = 0 := by
          nlinarith [ha00_nn.1, ha11_nn.1, hh₀_pos, hδ, hre0]
        exact Complex.ext hr0 ha00_nn.2.symm
      exact inSepCone_of_kronecker_conj hP'P hP'P
        (inSepCone_of_isPPT2_of_zero_topLeft hC₂ hc2_00)

/-! ## Section 6: 3-Step Dual-Range Product Subtraction Proof of Peres–Horodecki -/

/-- Dual-range product subtraction lemma: if `a, b ≠ 0`, `prodVec a b ∈ range C`, and
`prodVec a (star b) ∈ range (partialTransposeRight2 C)`, then subtracting
`min(t₁, t₂) • (a aᴴ ⊗ₖ b bᴴ)` leaves a PPT remainder `C'` whose kernels strictly enlarge
either `ker C` or `ker (partialTransposeRight2 C)`. -/
lemma dual_range_product_step {C : Op22} (hC : IsPPT2 C)
    {a b : Vec2} (ha : a ≠ 0) (hb : b ≠ 0)
    {u w : Vec22} (hu : C *ᵥ u = prodVec a b)
    (hw : partialTransposeRight2 C *ᵥ w = prodVec a (star b)) :
    ∃ (C' : Op22), IsPPT2 C' ∧ (InSepCone C' → InSepCone C) ∧
      (∀ x, C *ᵥ x = 0 → C' *ᵥ x = 0) ∧
      (∀ y, partialTransposeRight2 C *ᵥ y = 0 → partialTransposeRight2 C' *ᵥ y = 0) ∧
      (C' *ᵥ u = 0 ∨ partialTransposeRight2 C' *ᵥ w = 0) := by
  have hv_ne : prodVec a b ≠ 0 := prodVec_ne_zero ha hb
  have hsb_ne : star b ≠ 0 := fun h ↦ hb (star_injective (by simpa using h))
  have hvt_ne : prodVec a (star b) ≠ 0 := prodVec_ne_zero ha hsb_ne
  obtain ⟨hs₁, hstep₁⟩ := rankOne_sub_step hC.1 hu hv_ne
  obtain ⟨hs₂, hstep₂⟩ := rankOne_sub_step hC.2 hw hvt_ne
  set t₁ : ℝ := ((star u ⬝ᵥ prodVec a b).re)⁻¹
  set t₂ : ℝ := ((star w ⬝ᵥ prodVec a (star b)).re)⁻¹
  set t : ℝ := min t₁ t₂
  have ht_pos : 0 < t := lt_min (inv_pos.mpr hs₁) (inv_pos.mpr hs₂)
  obtain ⟨hpsd₁, hker₁, hdrop₁⟩ := hstep₁ t ht_pos.le (min_le_left t₁ t₂)
  obtain ⟨hpsd₂, hker₂, hdrop₂⟩ := hstep₂ t ht_pos.le (min_le_right t₁ t₂)
  let C' : Op22 := C - (t : ℂ) • vecMulVec (prodVec a b) (star (prodVec a b))
  have hptC' : partialTransposeRight2 C' =
      partialTransposeRight2 C -
        (t : ℂ) • vecMulVec (prodVec a (star b)) (star (prodVec a (star b))) := by
    have h1 : partialTransposeRight2 (vecMulVec (prodVec a b) (star (prodVec a b))) =
        vecMulVec (prodVec a (star b)) (star (prodVec a (star b))) :=
      partialTransposeRight2_prod_rankOne a b
    ext i j
    have h2 := congrFun (congrFun h1 i) j
    simp only [C', partialTransposeRight2, Matrix.sub_apply, Matrix.smul_apply] at h2 ⊢
    rw [h2]
  refine ⟨C', ⟨hpsd₁, hptC'.symm ▸ hpsd₂⟩, ?_, hker₁, fun y hy ↦ ?_, ?_⟩
  · intro hC'_sep
    have hterm : InSepCone (((t : ℂ) • vecMulVec a (star a)) ⊗ₖ vecMulVec b (star b)) :=
      inSepCone_single
        ((posSemidef_vecMulVec_self_star a).smul (Complex.zero_le_real.mpr ht_pos.le))
        (posSemidef_vecMulVec_self_star b)
    have hsum : C' + (((t : ℂ) • vecMulVec a (star a)) ⊗ₖ vecMulVec b (star b)) = C := by
      rw [smul_kronecker, prod_rankOne_eq_vecMulVec]
      simp [C']
    rw [← hsum]
    exact inSepCone_add hC'_sep hterm
  · rw [hptC']
    exact hker₂ y hy
  · rcases min_cases t₁ t₂ with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
    · exact Or.inl (hdrop₁ ht_eq)
    · rw [hptC']
      exact Or.inr (hdrop₂ ht_eq)

/-- **Step 3 (`(1, 1)` Dual Kernel):** Any two-qubit PPT matrix `C` possessing nonzero vectors
`φ ∈ ker C` and `ψ ∈ ker (partialTransposeRight2 C)` lies in `InSepCone`. -/
lemma inSepCone_of_isPPT2_of_dual_ker {C : Op22} (hC : IsPPT2 C)
    {φ ψ : Vec22} (hφ : φ ≠ 0) (hψ : ψ ≠ 0)
    (hkφ : C *ᵥ φ = 0) (hkψ : partialTransposeRight2 C *ᵥ ψ = 0) : InSepCone C := by
  by_cases h2₁ : ∃ x : Vec22, C *ᵥ x = 0 ∧ ∀ c : ℂ, x ≠ c • φ
  · obtain ⟨x, hkx, hnx⟩ := h2₁
    exact inSepCone_of_isPPT2_of_two_ker hC hφ hnx hkφ hkx
  · push Not at h2₁
    by_cases h2₂ : ∃ y : Vec22, partialTransposeRight2 C *ᵥ y = 0 ∧ ∀ c : ℂ, y ≠ c • ψ
    · obtain ⟨y, hky, hny⟩ := h2₂
      exact inSepCone_iff_partialTransposeRight2.mp
        (inSepCone_of_isPPT2_of_two_ker (isPPT2_partialTransposeRight2 hC) hψ hny hkψ hky)
    · push Not at h2₂
      by_cases hdetφ : φ (0, 0) * φ (1, 1) - φ (0, 1) * φ (1, 0) = 0
      · exact inSepCone_of_isPPT2_of_det_ker_zero hC hφ hkφ hdetφ
      · by_cases hdetψ : ψ (0, 0) * ψ (1, 1) - ψ (0, 1) * ψ (1, 0) = 0
        · exact inSepCone_iff_partialTransposeRight2.mp
            (inSepCone_of_isPPT2_of_det_ker_zero (isPPT2_partialTransposeRight2 hC) hψ hkψ hdetψ)
        · -- Normalize `matOfVec φ` to `singletMat` via `1 ⊗ₖ Q`
          let Φ : Op2 := matOfVec φ
          let B : Op2 := inv2x2 Φ * singletMat
          have hΦinv : Φ * inv2x2 Φ = 1 := mul_inv2x2 hdetφ
          have hdetInv : inv2x2 Φ 0 0 * inv2x2 Φ 1 1 - inv2x2 Φ 0 1 * inv2x2 Φ 1 0 ≠ 0 := by
            have h1 : (Φ * inv2x2 Φ).det = 1 := by rw [hΦinv, det_one]
            rw [det_mul, det_fin_two, det_fin_two] at h1
            intro h0
            rw [h0, mul_zero] at h1
            exact zero_ne_one h1
          have hdetB : B 0 0 * B 1 1 - B 0 1 * B 1 0 ≠ 0 := by
            have : B.det = (inv2x2 Φ).det * singletMat.det := det_mul _ _
            have hJs : singletMat.det = 1 := by simp [singletMat, det_fin_two]
            rw [hJs, mul_one, det_fin_two, det_fin_two] at this
            rwa [this]
          let Qinv : Op2 := Bᴴᵀ
          have hdetQinv : Qinv 0 0 * Qinv 1 1 - Qinv 0 1 * Qinv 1 0 ≠ 0 := by
            have : Qinv 0 0 * Qinv 1 1 - Qinv 0 1 * Qinv 1 0 =
                star (B 0 0 * B 1 1 - B 0 1 * B 1 0) := by
              simp [Qinv, conjTranspose_apply, transpose_apply]
            rw [this]
            exact star_ne_zero.mpr hdetB
          let Q : Op2 := inv2x2 Qinv
          have hQQ : Qinv * Q = 1 := mul_inv2x2 hdetQinv
          let C₁ : Op22 := ((1 : Op2) ⊗ₖ Q) * C * ((1 : Op2) ⊗ₖ Q)ᴴ
          have hC₁ : IsPPT2 C₁ := isPPT2_kronecker_conj 1 Q hC
          have hSing₁ : C₁ *ᵥ singletVec = 0 := by
            have hΦB : Φ * B = singletMat := by
              simp [B, ← Matrix.mul_assoc, hΦinv]
            have hQinvHT : Qinvᴴᵀ = B := by
              ext i j; simp [Qinv]
            have hmap : ((1 : Op2) ⊗ₖ Qinvᴴ) *ᵥ φ = singletVec := by
              have h1 : φ = vecOfMat Φ := rfl
              rw [h1, kronecker_mulVec_vecOfMat, Matrix.one_mul, hQinvHT, hΦB]
              rfl
            have hcancel : ((1 : Op2) ⊗ₖ Q)ᴴ *ᵥ singletVec = φ := by
              rw [← hmap, conjTranspose_kronecker, conjTranspose_one, mulVec_mulVec,
                ← mul_kronecker_mul, Matrix.mul_one]
              have hQhc : Qᴴ * Qinvᴴ = 1 := by
                rw [← conjTranspose_mul, hQQ, conjTranspose_one]
              rw [hQhc, one_kronecker_one, one_mulVec]
            simp only [C₁, Matrix.mul_assoc, ← mulVec_mulVec, hcancel, hkφ, mulVec_zero]
          -- Map `ψ` to `ψ₁ ∈ ker (partialTransposeRight2 C₁)`
          let ψ₁ : Vec22 := ((1 : Op2) ⊗ₖ Qinvᵀ) *ᵥ ψ
          have hψ₁_ne : ψ₁ ≠ 0 := by
            intro h0
            have hback : ((1 : Op2) ⊗ₖ Qᵀ) *ᵥ ψ₁ = ψ := by
              simp only [ψ₁, mulVec_mulVec, ← mul_kronecker_mul, Matrix.mul_one, ← transpose_mul,
                hQQ, transpose_one, one_kronecker_one, one_mulVec]
            rw [h0, mulVec_zero] at hback
            exact hψ hback.symm
          have hkψ₁ : partialTransposeRight2 C₁ *ᵥ ψ₁ = 0 := by
            rw [partialTransposeRight2_kronecker_conj]
            have hcancel : ((1 : Op2) ⊗ₖ Qᴴᵀ)ᴴ *ᵥ ψ₁ = ψ := by
              simp only [ψ₁, conjTranspose_kronecker, conjTranspose_one, mulVec_mulVec,
                ← mul_kronecker_mul, Matrix.mul_one]
              have hQt : Qᴴᵀᴴ = Qᵀ := by ext i j; simp
              rw [hQt, ← transpose_mul, hQQ, transpose_one, one_kronecker_one, one_mulVec]
            simp only [Matrix.mul_assoc, ← mulVec_mulVec, hcancel, hkψ, mulVec_zero]
          -- Apply Swap-Conjugation Symmetry to `ψ₁`
          let ψ₁' : Vec22 := swapVec (star ψ₁)
          have hkψ₁' : partialTransposeRight2 C₁ *ᵥ ψ₁' = 0 :=
            singlet_pt_swap_star_ker hC₁.1.isHermitian hSing₁ hkψ₁
          by_cases h2_pt₁ : ∃ y : Vec22, partialTransposeRight2 C₁ *ᵥ y = 0 ∧ ∀ c : ℂ, y ≠ c • ψ₁
          · obtain ⟨y, hky, hny⟩ := h2_pt₁
            exact inSepCone_of_kronecker_conj (Matrix.mul_one 1) hQQ
              (inSepCone_iff_partialTransposeRight2.mp
                (inSepCone_of_isPPT2_of_two_ker (isPPT2_partialTransposeRight2 hC₁) hψ₁_ne hny
                  hkψ₁ hky))
          · push Not at h2_pt₁
            by_cases h2_c₁ : ∃ x : Vec22, C₁ *ᵥ x = 0 ∧ ∀ c : ℂ, x ≠ c • singletVec
            · obtain ⟨x, hkx, hnx⟩ := h2_c₁
              have hSing_ne : singletVec ≠ 0 := by
                intro h
                have : (1 : ℂ) = 0 := by
                  simpa [singletVec, vecOfMat, singletMat] using congrFun h ((0 : Fin 2), (1 : Fin 2))
                exact one_ne_zero this
              exact inSepCone_of_kronecker_conj (Matrix.mul_one 1) hQQ
                (inSepCone_of_isPPT2_of_two_ker hC₁ hSing_ne hnx hSing₁ hkx)
            · push Not at h2_c₁
              obtain ⟨lam, hlam⟩ := h2_pt₁ ψ₁' hkψ₁'
              have hlam_norm : star lam * lam = 1 := by
                have hinv_swap : swapVec (star ψ₁') = ψ₁ := by
                  ext ⟨i, j⟩; simp [ψ₁', swapVec]
                have htwice : swapVec (star ψ₁') = (star lam * lam) • ψ₁ := by
                  have h1 : swapVec (star ψ₁') = star lam • swapVec (star ψ₁) := by
                    ext ⟨i, j⟩; simp [hlam, swapVec]
                  rw [h1, show swapVec (star ψ₁) = ψ₁' from rfl, hlam, smul_smul]
                rw [hinv_swap] at htwice
                obtain ⟨p, hp⟩ : ∃ p, ψ₁ p ≠ 0 := by
                  by_contra hall; push Not at hall; exact hψ₁_ne (funext hall)
                have hp_eq := congrFun htwice p
                simp only [Pi.smul_apply, smul_eq_mul] at hp_eq
                exact mul_right_cancel₀ hp (by simpa using hp_eq.symm)
              obtain ⟨μ, hμ_sq⟩ := complex_exists_sq_eq lam
              have hμ_ne : μ ≠ 0 := by
                intro h0
                rw [h0, mul_zero] at hμ_sq
                rw [← hμ_sq, mul_zero] at hlam_norm
                exact zero_ne_one hlam_norm
              have hμ_norm : star μ * μ = 1 := by
                have hsq2 : (star μ * μ) * (star μ * μ) = 1 := by
                  calc (star μ * μ) * (star μ * μ)
                      = star (μ * μ) * (μ * μ) := by simp [star_mul']; ring
                    _ = 1 := by rw [hμ_sq, hlam_norm]
                set rμ : ℝ := μ.re ^ 2 + μ.im ^ 2
                have hrμ_nn : 0 ≤ rμ := by positivity
                have hrμ_eq : star μ * μ = (rμ : ℂ) := star_mul_self_eq_re_sq_add_im_sq μ
                rw [hrμ_eq] at hsq2 ⊢
                have hrμ_sq : rμ * rμ = 1 := by
                  exact_mod_cast hsq2
                have hrμ1 : rμ = 1 := by nlinarith [hrμ_nn, hrμ_sq]
                simp [hrμ1]
              let ψH : Vec22 := μ • ψ₁
              have hψH_ne : ψH ≠ 0 := smul_ne_zero hμ_ne hψ₁_ne
              have hkψH : partialTransposeRight2 C₁ *ᵥ ψH = 0 := by
                simp [ψH, mulVec_smul, hkψ₁]
              have hψH_sym : swapVec (star ψH) = ψH := by
                have h1 : swapVec (star ψH) = star μ • ψ₁' := by
                  ext ⟨i, j⟩; simp [ψH, ψ₁', swapVec]
                rw [h1, hlam, ← hμ_sq, smul_smul, ← mul_assoc, hμ_norm, one_mul]
              let H : Op2 := matOfVec ψH
              have hH_herm : H.IsHermitian := by
                ext i j
                have := congrFun hψH_sym (i, j)
                simpa [H, matOfVec, swapVec, conjTranspose_apply] using this
              have hSing_ne : singletVec ≠ 0 := by
                intro h
                have : (1 : ℂ) = 0 := by
                  simpa [singletVec, vecOfMat, singletMat] using congrFun h ((0 : Fin 2), (1 : Fin 2))
                exact one_ne_zero this
              rcases singlet_hermitian_pt_ker_or_isotropic hC₁ hSing₁ hH_herm hkψH with
                hC₁_sep | ⟨a, ha_ne, ha_orth⟩
              · exact inSepCone_of_kronecker_conj (Matrix.mul_one 1) hQQ hC₁_sep
              · have horth_sing : ∀ x, C₁ *ᵥ x = 0 → star x ⬝ᵥ prodVec a a = 0 := by
                  intro x hx
                  obtain ⟨c, rfl⟩ := h2_c₁ x hx
                  simp only [singletVec, vecOfMat, singletMat, prodVec,
                    dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, of_apply, cons_val_zero,
                    cons_val_one, Pi.star_apply, Pi.smul_apply, star_mul', star_zero,
                    star_one, star_neg, smul_eq_mul]
                  ring
                have horth_pt : ∀ y, partialTransposeRight2 C₁ *ᵥ y = 0 →
                    star y ⬝ᵥ prodVec a (star a) = 0 := by
                  intro y hy
                  obtain ⟨c, rfl⟩ := h2_pt₁ y hy
                  have hψ₁_from_H : ψ₁ = μ⁻¹ • vecOfMat H := by
                    ext p
                    simp [H, vecOfMat, matOfVec, ψH, inv_mul_cancel_left₀ hμ_ne]
                  rw [hψ₁_from_H, smul_smul, star_smul, smul_dotProduct, ha_orth, smul_zero]
                obtain ⟨u₁, hu₁⟩ := exists_mulVec_of_ker_orth hC₁.1.isHermitian horth_sing
                obtain ⟨w₁, hw₁⟩ := exists_mulVec_of_ker_orth hC₁.2.isHermitian horth_pt
                obtain ⟨C₁', hC₁'_ppt, hC₁'_lift, hker_c₁, hker_pt₁, hdrop⟩ :=
                  dual_range_product_step hC₁ ha_ne ha_ne hu₁ hw₁
                have hC₁'_sep : InSepCone C₁' := by
                  rcases hdrop with hu₁_ker | hw₁_ker
                  · have hnu₁ : ∀ c : ℂ, u₁ ≠ c • singletVec := by
                      intro c hc
                      have h0 : C₁ *ᵥ u₁ = 0 := by rw [hc, mulVec_smul, hSing₁, smul_zero]
                      exact prodVec_ne_zero ha_ne ha_ne (hu₁.symm.trans h0)
                    exact inSepCone_of_isPPT2_of_two_ker hC₁'_ppt hSing_ne hnu₁
                      (hker_c₁ _ hSing₁) hu₁_ker
                  · have hnw₁ : ∀ c : ℂ, w₁ ≠ c • ψ₁ := by
                      intro c hc
                      have h0 : partialTransposeRight2 C₁ *ᵥ w₁ = 0 := by
                        rw [hc, mulVec_smul, hkψ₁, smul_zero]
                      have hsb : star a ≠ 0 := fun h ↦ ha_ne (star_injective (by simpa using h))
                      exact prodVec_ne_zero ha_ne hsb (hw₁.symm.trans h0)
                    exact inSepCone_iff_partialTransposeRight2.mp
                      (inSepCone_of_isPPT2_of_two_ker (isPPT2_partialTransposeRight2 hC₁'_ppt)
                        hψ₁_ne hnw₁ (hker_pt₁ _ hkψ₁) hw₁_ker)
                exact inSepCone_of_kronecker_conj (Matrix.mul_one 1) hQQ (hC₁'_lift hC₁'_sep)

/-- **Step 2 (Single Kernel):** Any two-qubit PPT matrix `C` with a nonzero vector `φ ∈ ker C`
lies in `InSepCone`. -/
lemma inSepCone_of_isPPT2_of_single_ker {C : Op22} (hC : IsPPT2 C)
    {φ : Vec22} (hφ : φ ≠ 0) (hkφ : C *ᵥ φ = 0) : InSepCone C := by
  by_cases hψ_ex : ∃ ψ : Vec22, ψ ≠ 0 ∧ partialTransposeRight2 C *ᵥ ψ = 0
  · obtain ⟨ψ, hψ, hkψ⟩ := hψ_ex
    exact inSepCone_of_isPPT2_of_dual_ker hC hφ hψ hkφ hkψ
  · push Not at hψ_ex
    by_cases h2₁ : ∃ x : Vec22, C *ᵥ x = 0 ∧ ∀ c : ℂ, x ≠ c • φ
    · obtain ⟨x, hkx, hnx⟩ := h2₁
      exact inSepCone_of_isPPT2_of_two_ker hC hφ hnx hkφ hkx
    · push Not at h2₁
      let a : Vec2 := ![(1 : ℂ), 0]
      have ha_ne : a ≠ 0 := vec2_one_zero_ne_zero
      let b : Vec2 :=
        if φ (0, 0) = 0 ∧ φ (0, 1) = 0 then ![(1 : ℂ), 0]
        else ![-star (φ (0, 1)), star (φ (0, 0))]
      have hb_ne : b ≠ 0 := by
        by_cases h0 : φ (0, 0) = 0 ∧ φ (0, 1) = 0
        · simp only [b, h0, and_self, ↓reduceIte]
          exact vec2_one_zero_ne_zero
        · simp only [b, h0, ↓reduceIte]
          intro hb0
          apply h0
          have h1 : (![-star (φ (0, 1)), star (φ (0, 0))] : Vec2) 0 = 0 := congrFun hb0 0
          have h2 : (![-star (φ (0, 1)), star (φ (0, 0))] : Vec2) 1 = 0 := congrFun hb0 1
          simp only [cons_val_zero, cons_val_one] at h1 h2
          exact ⟨star_eq_zero.mp h2, star_eq_zero.mp (neg_eq_zero.mp h1)⟩
      have hφ_orth : star φ ⬝ᵥ prodVec a b = 0 := by
        by_cases h0 : φ (0, 0) = 0 ∧ φ (0, 1) = 0
        · simp [b, h0, a, prodVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
        · simp [b, h0, a, prodVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
          ring
      have horth₁ : ∀ x, C *ᵥ x = 0 → star x ⬝ᵥ prodVec a b = 0 := by
        intro x hx
        obtain ⟨c, rfl⟩ := h2₁ x hx
        rw [star_smul, smul_dotProduct, hφ_orth, smul_zero]
      have horth₂ : ∀ y, partialTransposeRight2 C *ᵥ y = 0 →
          star y ⬝ᵥ prodVec a (star b) = 0 := by
        intro y hy
        have hy0 : y = 0 := by
          by_contra hne
          exact hψ_ex y hne hy
        simp [hy0]
      obtain ⟨u, hu⟩ := exists_mulVec_of_ker_orth hC.1.isHermitian horth₁
      obtain ⟨w, hw⟩ := exists_mulVec_of_ker_orth hC.2.isHermitian horth₂
      obtain ⟨C', hC'_ppt, hC'_lift, hker₁, _, hdrop⟩ :=
        dual_range_product_step hC ha_ne hb_ne hu hw
      refine hC'_lift ?_
      rcases hdrop with hu_ker | hw_ker
      · have hnu : ∀ c : ℂ, u ≠ c • φ := by
          intro c hc
          have h0 : C *ᵥ u = 0 := by rw [hc, mulVec_smul, hkφ, smul_zero]
          exact prodVec_ne_zero ha_ne hb_ne (hu.symm.trans h0)
        exact inSepCone_of_isPPT2_of_two_ker hC'_ppt hφ hnu (hker₁ _ hkφ) hu_ker
      · have hw_ne : w ≠ 0 := by
          intro hw0
          rw [hw0, mulVec_zero] at hw
          have hsb : star b ≠ 0 := fun h ↦ hb_ne (star_injective (by simpa using h))
          exact prodVec_ne_zero ha_ne hsb hw.symm
        exact inSepCone_of_isPPT2_of_dual_ker hC'_ppt hφ hw_ne (hker₁ _ hkφ) hw_ker

/-- **Woronowicz (1976) / Peres–Horodecki (1996) Two-Qubit Separability Theorem:**
Every `4 × 4` positive semidefinite operator on `ℂ² ⊗ ℂ²` with positive semidefinite right partial
transpose lies in the bipartite separable cone `InSepCone`. -/
theorem inSepCone_of_isPPT2 {C : Op22} (hC : IsPPT2 C) : InSepCone C := by
  by_cases hφ_ex : ∃ φ : Vec22, φ ≠ 0 ∧ C *ᵥ φ = 0
  · obtain ⟨φ, hφ, hkφ⟩ := hφ_ex
    exact inSepCone_of_isPPT2_of_single_ker hC hφ hkφ
  · push Not at hφ_ex
    by_cases hψ_ex : ∃ ψ : Vec22, ψ ≠ 0 ∧ partialTransposeRight2 C *ᵥ ψ = 0
    · obtain ⟨ψ, hψ, hkψ⟩ := hψ_ex
      exact inSepCone_iff_partialTransposeRight2.mp
        (inSepCone_of_isPPT2_of_single_ker (isPPT2_partialTransposeRight2 hC) hψ hkψ)
    · push Not at hψ_ex
      let a : Vec2 := ![(1 : ℂ), 0]
      have ha_ne : a ≠ 0 := vec2_one_zero_ne_zero
      have horth₁ : ∀ x, C *ᵥ x = 0 → star x ⬝ᵥ prodVec a a = 0 := by
        intro x hx
        have hx0 : x = 0 := by by_contra hne; exact hφ_ex x hne hx
        simp [hx0]
      have horth₂ : ∀ y, partialTransposeRight2 C *ᵥ y = 0 →
          star y ⬝ᵥ prodVec a (star a) = 0 := by
        intro y hy
        have hy0 : y = 0 := by by_contra hne; exact hψ_ex y hne hy
        simp [hy0]
      obtain ⟨u, hu⟩ := exists_mulVec_of_ker_orth hC.1.isHermitian horth₁
      obtain ⟨w, hw⟩ := exists_mulVec_of_ker_orth hC.2.isHermitian horth₂
      obtain ⟨C', hC'_ppt, hC'_lift, _, _, hdrop⟩ :=
        dual_range_product_step hC ha_ne ha_ne hu hw
      refine hC'_lift ?_
      rcases hdrop with hu_ker | hw_ker
      · have hu_ne : u ≠ 0 := by
          intro hu0; rw [hu0, mulVec_zero] at hu
          exact prodVec_ne_zero ha_ne ha_ne hu.symm
        exact inSepCone_of_isPPT2_of_single_ker hC'_ppt hu_ne hu_ker
      · have hw_ne : w ≠ 0 := by
          intro hw0; rw [hw0, mulVec_zero] at hw
          have hsa : star a ≠ 0 := fun h ↦ ha_ne (star_injective (by simpa using h))
          exact prodVec_ne_zero ha_ne hsa hw.symm
        exact inSepCone_iff_partialTransposeRight2.mp
          (inSepCone_of_isPPT2_of_single_ker (isPPT2_partialTransposeRight2 hC'_ppt) hw_ne hw_ker)

/-! ## Section 7: Choi Complete Positivity and Qubit PPT Map Composition -/

open scoped MatrixOrder in
/-- Choi's theorem (positivity preservation direction): if `choiMatrix2 Ψ` is positive semidefinite,
then `Ψ` maps positive semidefinite operators to positive semidefinite operators. -/
lemma cp_map_posSemidef (Ψ : Op2 →ₗ[ℂ] Op2) (hΨ : (choiMatrix2 Ψ).PosSemidef)
    {Y : Op2} (hY : Y.PosSemidef) : (Ψ Y).PosSemidef := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  let S : Fin 2 → Matrix (Fin 2 × Fin 2) (Fin 2) ℂ := fun t p v ↦
    if p.2 = v then L t p.1 else 0
  have hEq : Ψ Y = ∑ t : Fin 2, (S t)ᴴ * choiMatrix2 Ψ * S t := by
    have hYsum : Y = ∑ b : Fin 2, ∑ c : Fin 2, Y b c • Matrix.single b c (1 : ℂ) := by
      simpa [Matrix.smul_single] using matrix_eq_sum_single Y
    have hLY : ∀ b c, Y b c = ∑ t : Fin 2, star (L t b) * L t c := by
      intro b c
      have := congrFun (congrFun hL b) c
      simpa [star_eq_conjTranspose, Matrix.mul_apply] using this
    have hS_apply : ∀ (t u v : Fin 2), ((S t)ᴴ * choiMatrix2 Ψ * S t) u v =
        ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2,
          star (S t p u) * choiMatrix2 Ψ p q * S t q v := by
      intro t u v
      simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    have hΨY : Ψ Y = ∑ b : Fin 2, ∑ c : Fin 2, Y b c • Ψ (Matrix.single b c (1 : ℂ)) := by
      conv_lhs => rw [hYsum]
      simp only [map_sum, LinearMap.map_smul]
    rw [hΨY]
    ext u v
    simp only [Matrix.sum_apply, hLY, hS_apply, S, choiMatrix2,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    fin_cases u <;> fin_cases v <;> (simp; ring)
  rw [hEq]
  exact posSemidef_sum _ fun t _ ↦ hΨ.conjTranspose_mul_mul_same (S t)

/-- **Qubit PPT Composition Theorem (`PPTCompositionConjecture 2 2 2`):**
If `Φ : Op2 →ₗ[ℂ] Op2` is PPT (`(choiMatrix2 Φ).PosSemidef` and
`(partialTransposeRight2 (choiMatrix2 Φ)).PosSemidef`) and `Ψ : Op2 →ₗ[ℂ] Op2` is completely
positive (`(choiMatrix2 Ψ).PosSemidef`), then `choiMatrix2 (Ψ.comp Φ)` lies in the separable cone
`InSepCone`. -/
theorem ppt_composition_dim_two (Φ Ψ : Op2 →ₗ[ℂ] Op2)
    (hΦ_cp : (choiMatrix2 Φ).PosSemidef)
    (hΦ_pt : (partialTransposeRight2 (choiMatrix2 Φ)).PosSemidef)
    (hΨ_cp : (choiMatrix2 Ψ).PosSemidef) :
    InSepCone (choiMatrix2 (Ψ.comp Φ)) := by
  obtain ⟨k, X, Y, hX, hY, hChoi⟩ := inSepCone_of_isPPT2 (C := choiMatrix2 Φ) ⟨hΦ_cp, hΦ_pt⟩
  refine ⟨k, X, fun r ↦ Ψ (Y r), hX, fun r ↦ cp_map_posSemidef Ψ hΨ_cp (hY r), ?_⟩
  ext ⟨i, u⟩ ⟨j, v⟩
  have hΦ_ij : Φ (Matrix.single i j 1) = ∑ r : Fin k, X r i j • Y r := by
    ext b c
    have hc := congrFun (congrFun hChoi (i, b)) (j, c)
    simpa [choiMatrix2, Matrix.sum_apply, kronecker_apply] using hc
  simp only [choiMatrix2, LinearMap.comp_apply, hΦ_ij, map_sum, map_smul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronecker_apply]

end

end OQP38PeresHorodecki
