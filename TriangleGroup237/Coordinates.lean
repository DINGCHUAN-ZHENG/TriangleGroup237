/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Tactic.ComputeDegree
public import TriangleGroup237.Generators

/-!
# Integral coordinates

Every element of the (2,3,7) triangle group is a combination of `1`, `A`, `B`, `A * B` whose
coefficients are integral polynomials in `lam = 2 cos (π / 7)`. The structure `Coordinates` records
the four coefficients as elements of `ℤ[X]`, and `Coordinates.toMatrix h r s` evaluates them at the
matrices `!![0, 1; -1, 0]` and `!![h, -r; s, h]` over a commutative ring. For `2 * h = 1` and
`h ^ 2 + r * s = 1` the evaluation is multiplicative. In classical terms, the triangle group
consists of elements of norm one in a quaternion order over `ℤ[lam]`.

The determinant is given by the norm form `Coordinates.norm`. Since the cubic polynomial of `lam` is
irreducible, an identity between integral polynomials in `lam` also holds at the other two real
roots of the cubic, and at its root `-2` in `ZMod 7`.
-/

@[expose] public section

noncomputable section

namespace TriangleGroup237

open Matrix Polynomial
open scoped MatrixGroups

/-! ### The cubic polynomial -/

/-- The polynomial `X ^ 3 - X ^ 2 - 2 * X + 1`, the minimal polynomial of `2 cos (π / 7)`. -/
def cubic : ℤ[X] := X ^ 3 - X ^ 2 - 2 * X + 1

/-- Evaluation of the cubic polynomial. -/
theorem aeval_cubic {K : Type*} [CommRing K] (x : K) :
    aeval x cubic = x ^ 3 - x ^ 2 - 2 * x + 1 := by
  simp [cubic, map_ofNat]

/-- The cubic polynomial is monic. -/
theorem cubic_monic : cubic.Monic := by
  unfold cubic
  monicity!

private theorem cubic_natDegree : cubic.natDegree = 3 := by
  unfold cubic
  compute_degree!

/-- The cubic polynomial is irreducible, since it has no root modulo two. -/
theorem cubic_irreducible : Irreducible cubic := by
  refine Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) _ cubic_monic ?_
  have hm : (cubic.map (Int.castRingHom (ZMod 2))).Monic := cubic_monic.map _
  have hd : (cubic.map (Int.castRingHom (ZMod 2))).natDegree = 3 := by
    rw [cubic_monic.natDegree_map, cubic_natDegree]
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    Multiset.eq_zero_iff_forall_notMem]
  intro x hx
  have h : x ^ 3 - x ^ 2 - 2 * x + 1 = 0 := by
    simpa [cubic, eval_map] using isRoot_of_mem_roots hx
  exact (by decide : ∀ y : ZMod 2, y ^ 3 - y ^ 2 - 2 * y + 1 ≠ 0) x h

/-- An integral polynomial vanishes at a given real root of the cubic polynomial if and only if it
is divisible by the cubic polynomial. -/
theorem aeval_eq_zero_iff_dvd {x : ℝ} (hx : aeval x cubic = 0) (p : ℤ[X]) :
    aeval x p = 0 ↔ cubic ∣ p := by
  have hint : IsIntegral ℤ x := ⟨cubic, cubic_monic, hx⟩
  have hdvd : minpoly ℤ x ∣ cubic := minpoly.isIntegrallyClosed_dvd hint hx
  have hassoc : Associated cubic (minpoly ℤ x) :=
    (cubic_irreducible.dvd_iff.mp hdvd).resolve_left (minpoly.not_isUnit ℤ x)
  rw [minpoly.isIntegrallyClosed_dvd_iff hint, hassoc.dvd_iff_dvd_left]

/-- The number `lam = 2 cos (π / 7)` is a root of the cubic polynomial. -/
theorem aeval_lam_cubic : aeval lam cubic = 0 := by
  rw [aeval_cubic, lam_cubic]

/-! ### Coordinates and their multiplication -/

/-- Four integral polynomials, read as the coefficients of `1`, `A`, `B` and `A * B`. -/
structure Coordinates where
  /-- The coefficient of the identity matrix. -/
  one : ℤ[X]
  /-- The coefficient of the first generator. -/
  a : ℤ[X]
  /-- The coefficient of the second generator. -/
  b : ℤ[X]
  /-- The coefficient of the product of the two generators. -/
  ab : ℤ[X]

namespace Coordinates

/-- The product of two coordinate vectors, computed from the relations `A ^ 2 = -1`,
`B ^ 2 = B - 1` and `B * A = X + A - A * B`. -/
def mul (p q : Coordinates) : Coordinates where
  one := p.one * q.one - p.a * q.a - p.b * q.b - p.ab * q.ab + X * p.b * q.a - p.ab * q.a
  a := p.one * q.a + p.a * q.one + p.b * q.a + p.b * q.ab + X * p.ab * q.a - p.ab * q.b
  b := p.one * q.b + p.b * q.one + p.b * q.b - p.a * q.ab + X * p.b * q.ab + p.ab * q.a
  ab := p.one * q.ab + p.ab * q.one + p.a * q.b - p.b * q.a + p.ab * q.b + X * p.ab * q.ab

/-- The trace of a coordinate vector, an integral polynomial in `2 cos (π / 7)`. -/
def trace (p : Coordinates) : ℤ[X] := 2 * p.one + p.b + X * p.ab

/-- The norm form, whose value is the determinant of the corresponding matrix. -/
def norm (p : Coordinates) : ℤ[X] :=
  p.one ^ 2 + p.a ^ 2 + p.b ^ 2 + p.ab ^ 2 + p.one * p.b + X * p.one * p.ab - X * p.a * p.b +
    p.a * p.ab

section Evaluation

variable {K : Type*} [CommRing K]

/-- The matrix `one + a * A + b * B + ab * (A * B)` over a commutative ring, where
`A = !![0, 1; -1, 0]` and `B = !![h, -r; s, h]`, and the variable of the coefficients is sent to
the trace `r + s` of `A * B`. -/
def toMatrix (h r s : K) (p : Coordinates) : Matrix (Fin 2) (Fin 2) K :=
  !![aeval (r + s) p.one + h * aeval (r + s) p.b + s * aeval (r + s) p.ab,
     aeval (r + s) p.a - r * aeval (r + s) p.b + h * aeval (r + s) p.ab;
     -aeval (r + s) p.a + s * aeval (r + s) p.b - h * aeval (r + s) p.ab,
     aeval (r + s) p.one + h * aeval (r + s) p.b + r * aeval (r + s) p.ab]

variable {h r s : K}

/-- Evaluation of coordinates at matrices is multiplicative. -/
theorem toMatrix_mul (hh : 2 * h = 1) (hrs : h ^ 2 + r * s = 1) (p q : Coordinates) :
    (p.mul q).toMatrix h r s = p.toMatrix h r s * q.toMatrix h r s := by
  simp only [toMatrix, mul, map_add, map_sub, map_mul, aeval_X, Matrix.mul_fin_two]
  congr! 3 <;> grind

/-- The trace of the evaluated matrix. -/
theorem trace_toMatrix (hh : 2 * h = 1) (p : Coordinates) :
    (p.toMatrix h r s).trace = aeval (r + s) p.trace := by
  simp only [toMatrix, trace, map_add, map_mul, aeval_X, trace_fin_two_of, map_ofNat]
  linear_combination aeval (r + s) p.b * hh

/-- The determinant of the evaluated matrix. -/
theorem det_toMatrix (hh : 2 * h = 1) (hrs : h ^ 2 + r * s = 1) (p : Coordinates) :
    (p.toMatrix h r s).det = aeval (r + s) p.norm := by
  simp only [toMatrix, norm, map_add, map_sub, map_mul, map_pow, aeval_X, det_fin_two_of]
  grind

end Evaluation

/-- The coordinates of the identity. -/
def unit : Coordinates := ⟨1, 0, 0, 0⟩

/-- The coordinates of the adjugate matrix, that is, of the inverse for determinant one. -/
def conj (p : Coordinates) : Coordinates := ⟨p.one + p.b + X * p.ab, -p.a, -p.b, -p.ab⟩

/-- Congruence of two coordinate vectors modulo the cubic polynomial of `2 cos (π / 7)`. -/
def Congruent (p q : Coordinates) : Prop :=
  cubic ∣ p.one - q.one ∧ cubic ∣ p.a - q.a ∧ cubic ∣ p.b - q.b ∧ cubic ∣ p.ab - q.ab

/-- Congruent coordinates have the same matrix over any ring in which `r + s` is a root of the
cubic polynomial. -/
theorem Congruent.toMatrix_eq {K : Type*} [CommRing K] {h r s : K} {p q : Coordinates}
    (hpq : p.Congruent q) (hx : aeval (r + s) cubic = 0) :
    p.toMatrix h r s = q.toMatrix h r s := by
  have key {u v : ℤ[X]} (huv : cubic ∣ u - v) : aeval (r + s) u = aeval (r + s) v := by
    rw [← sub_eq_zero, ← map_sub]
    exact aeval_eq_zero_of_dvd_aeval_eq_zero huv hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hpq
  simp only [toMatrix, key h₁, key h₂, key h₃, key h₄]

/-! ### Coordinates of elements of the triangle group -/

/-- The real matrix with the given coordinates with respect to `1`, `A`, `B` and `A * B`. -/
def toReal (p : Coordinates) : Matrix (Fin 2) (Fin 2) ℝ := p.toMatrix (1 / 2) rootPlus rootMinus

/-- The real matrix of a coordinate vector as a combination of `1`, `A`, `B` and `A * B`. -/
theorem toReal_eq (p : Coordinates) : p.toReal = aeval lam p.one • 1 + aeval lam p.a • A.val +
    aeval lam p.b • B.val + aeval lam p.ab • (A * B).val := by
  rw [toReal, toMatrix, rootPlus_add_rootMinus, coe_AB, A, B]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The coordinates of the identity give the identity matrix. -/
theorem toReal_unit : unit.toReal = 1 := by simp [toReal_eq, unit]

/-- Congruent coordinates have the same real matrix. -/
theorem Congruent.toReal_eq {p q : Coordinates} (hpq : p.Congruent q) : p.toReal = q.toReal :=
  hpq.toMatrix_eq (by rw [rootPlus_add_rootMinus, aeval_lam_cubic])

/-- Multiplicativity for real matrices. -/
theorem toReal_mul (p q : Coordinates) : (p.mul q).toReal = p.toReal * q.toReal :=
  toMatrix_mul (by norm_num) (by linear_combination rootPlus_mul_rootMinus) p q

/-- The trace of a real matrix in terms of its coordinates. -/
theorem trace_toReal (p : Coordinates) : p.toReal.trace = aeval lam p.trace := by
  rw [toReal, trace_toMatrix (by norm_num), rootPlus_add_rootMinus]

/-- The determinant of a real matrix in terms of its coordinates. -/
theorem det_toReal (p : Coordinates) : p.toReal.det = aeval lam p.norm := by
  rw [toReal, det_toMatrix (by norm_num) (by linear_combination rootPlus_mul_rootMinus),
    rootPlus_add_rootMinus]

/-- The conjugate coordinates describe the adjugate matrix. -/
theorem toReal_conj (p : Coordinates) : p.conj.toReal = p.toReal.adjugate := by
  simp only [toReal, toMatrix, conj, map_add, map_neg, map_mul, aeval_X, adjugate_fin_two_of]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The coordinates of a real matrix are unique modulo the cubic polynomial of `lam`. -/
theorem congruent_of_toReal_eq {p q : Coordinates} (hpq : p.toReal = q.toReal) :
    p.Congruent q := by
  have h₀₀ := congrArg (fun M => M 0 0) hpq
  have h₀₁ := congrArg (fun M => M 0 1) hpq
  have h₁₀ := congrArg (fun M => M 1 0) hpq
  have h₁₁ := congrArg (fun M => M 1 1) hpq
  simp only [toReal, toMatrix, rootPlus_add_rootMinus, of_apply, cons_val', cons_val_zero,
    cons_val_one, cons_val_fin_one] at h₀₀ h₀₁ h₁₀ h₁₁
  have hne : rootPlus - rootMinus ≠ 0 := sub_ne_zero.mpr rootMinus_lt_rootPlus.ne'
  have hab : aeval lam p.ab = aeval lam q.ab := by
    apply mul_left_cancel₀ hne
    linear_combination h₁₁ - h₀₀
  have hb : aeval lam p.b = aeval lam q.b := by
    apply mul_left_cancel₀ hne
    linear_combination -h₀₁ - h₁₀
  have ha : aeval lam p.a = aeval lam q.a := by
    linear_combination h₀₁ + rootPlus * hb - hab / 2
  have hone : aeval lam p.one = aeval lam q.one := by
    linear_combination h₀₀ - hb / 2 - rootMinus * hab
  have key {u v : ℤ[X]} (huv : aeval lam u = aeval lam v) : cubic ∣ u - v := by
    rw [← aeval_eq_zero_iff_dvd aeval_lam_cubic, map_sub, huv, sub_self]
  exact ⟨key hone, key ha, key hb, key hab⟩

end Coordinates

/-- Every element of the triangle group is a combination of `1`, `A`, `B` and `A * B` whose
coefficients are integral polynomials in `2 cos (π / 7)`. -/
theorem exists_coordinates {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) :
    ∃ p : Coordinates, g.val = p.toReal := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain rfl | rfl := hx
    · exact ⟨⟨0, 1, 0, 0⟩, by simp [Coordinates.toReal_eq]⟩
    · exact ⟨⟨0, 0, 1, 0⟩, by simp [Coordinates.toReal_eq]⟩
  | one => exact ⟨.unit, Coordinates.toReal_unit.symm⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p.mul q, by rw [Coordinates.toReal_mul, SpecialLinearGroup.coe_mul, hp, hq]⟩
  | inv x _ hx =>
    obtain ⟨p, hp⟩ := hx
    exact ⟨p.conj, by rw [Coordinates.toReal_conj, SpecialLinearGroup.coe_inv, hp]⟩

end TriangleGroup237
