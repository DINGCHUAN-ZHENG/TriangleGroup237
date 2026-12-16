/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import TriangleGroup237.Classification
public import TriangleGroup237.Projective

/-!
# Reduction modulo seven

The cubic polynomial of `lam = 2 cos (π / 7)` has the root `-2` in `ZMod 7`. Evaluating the integral
coordinates of an element of the triangle group there defines a homomorphism `reduction` to
`SL(2, ZMod 7)`. It is well defined because the coordinates are unique modulo the cubic polynomial,
so no presentation of the triangle group is needed. The homomorphism is surjective. Its kernel is a
torsion-free normal subgroup of index `336` that acts without fixed points on the upper half-plane.
Composing with the projection to `PSL(2, ZMod 7)` gives a kernel of index `168`.
-/

@[expose] public section

noncomputable section

namespace TriangleGroup237

open Matrix (SpecialLinearGroup mul_fin_two trace_fin_two_of)
open Polynomial UpperHalfPlane
open scoped MatrixGroups

private theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

attribute [local instance] fact_prime_seven

/-! ### The homomorphism -/

private theorem aeval_mod_seven_cubic : aeval (2 + 3 : ZMod 7) cubic = 0 := by
  rw [aeval_cubic]
  decide

/-- Evaluation of coordinates at the generators `!![0, 1; -1, 0]` and `!![4, -2; 3, 4]` of
`SL(2, ZMod 7)`. -/
def Coordinates.toModSeven (p : Coordinates) : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  p.toMatrix 4 2 3

private theorem toModSeven_mul (p q : Coordinates) :
    (p.mul q).toModSeven = p.toModSeven * q.toModSeven :=
  Coordinates.toMatrix_mul (by decide) (by decide) p q

private theorem toModSeven_eq {p q : Coordinates} (h : p.toReal = q.toReal) :
    p.toModSeven = q.toModSeven :=
  (Coordinates.congruent_of_toReal_eq h).toMatrix_eq aeval_mod_seven_cubic

private theorem toModSeven_unit : Coordinates.unit.toModSeven = 1 := by
  rw [Coordinates.toModSeven, Coordinates.toMatrix, Coordinates.unit]
  simp [Matrix.one_fin_two]

/-- Coordinates of a real matrix of determinant one also have determinant one modulo seven. -/
theorem Coordinates.det_toModSeven {p : Coordinates} (h : p.toReal.det = 1) :
    p.toModSeven.det = 1 := by
  have hdvd : cubic ∣ p.norm - 1 := by
    rw [← aeval_eq_zero_iff_dvd aeval_lam_cubic, map_sub, map_one, ← Coordinates.det_toReal, h,
      sub_self]
  have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd aeval_mod_seven_cubic
  rw [map_sub, map_one, sub_eq_zero] at h0
  rw [Coordinates.toModSeven, Coordinates.det_toMatrix (by decide) (by decide), h0]

/-- Integral coordinates of an element of the triangle group, chosen arbitrarily. -/
def coords (g : triangleGroup) : Coordinates := (exists_coordinates g.prop).choose

/-- The chosen coordinates represent the given element. -/
theorem coords_spec (g : triangleGroup) : g.val.val = (coords g).toReal :=
  (exists_coordinates g.prop).choose_spec

/-- Reduction of the triangle group modulo the prime of `ℤ[2 cos (π / 7)]` above seven. -/
def reduction : triangleGroup →* SL(2, ZMod 7) where
  toFun g := ⟨(coords g).toModSeven,
    Coordinates.det_toModSeven (by rw [← coords_spec, g.val.det_coe])⟩
  map_one' := by
    apply Subtype.ext
    change (coords 1).toModSeven = 1
    rw [← toModSeven_unit]
    apply toModSeven_eq
    rw [← coords_spec, Coordinates.toReal_unit]
    rfl
  map_mul' g h := by
    apply Subtype.ext
    change (coords (g * h)).toModSeven = (coords g).toModSeven * (coords h).toModSeven
    rw [← toModSeven_mul]
    apply toModSeven_eq
    rw [← coords_spec, Coordinates.toReal_mul, ← coords_spec, ← coords_spec]
    rfl

/-- The reduction can be computed from any integral coordinates. -/
theorem coe_reduction {g : triangleGroup} {p : Coordinates} (hp : g.val.val = p.toReal) :
    (reduction g).val = p.toModSeven :=
  toModSeven_eq (p := coords g) (by rw [← coords_spec, hp])

/-- The image of the generator `A`. -/
theorem reduction_A : (reduction ⟨A, A_mem⟩).val = !![0, 1; -1, 0] := by
  rw [coe_reduction (p := ⟨0, 1, 0, 0⟩) (by simp [Coordinates.toReal_eq])]
  simp [Coordinates.toModSeven, Coordinates.toMatrix]

/-- The image of the generator `B`. -/
theorem reduction_B : (reduction ⟨B, B_mem⟩).val = !![4, -2; 3, 4] := by
  rw [coe_reduction (p := ⟨0, 0, 1, 0⟩) (by simp [Coordinates.toReal_eq])]
  simp [Coordinates.toModSeven, Coordinates.toMatrix]

/-! ### Surjectivity -/

private def upper (x : ZMod 7) : SL(2, ZMod 7) := ⟨!![1, x; 0, 1], by simp⟩

private def lower (x : ZMod 7) : SL(2, ZMod 7) := ⟨!![1, 0; x, 1], by simp⟩

private theorem upper_pow (x : ZMod 7) (n : ℕ) : upper x ^ n = upper (n * x) := by
  induction n with
  | zero =>
    apply Subtype.ext
    rw [pow_zero, SpecialLinearGroup.coe_one, Matrix.one_fin_two, upper, Nat.cast_zero, zero_mul]
  | succ n ih =>
    apply Subtype.ext
    rw [pow_succ, ih, SpecialLinearGroup.coe_mul]
    simp [upper, add_mul, add_comm]

private theorem lower_pow (x : ZMod 7) (n : ℕ) : lower x ^ n = lower (n * x) := by
  induction n with
  | zero =>
    apply Subtype.ext
    rw [pow_zero, SpecialLinearGroup.coe_one, Matrix.one_fin_two, lower, Nat.cast_zero, zero_mul]
  | succ n ih =>
    apply Subtype.ext
    rw [pow_succ, ih, SpecialLinearGroup.coe_mul]
    simp [lower, add_mul, add_comm]

private theorem upper_five : upper 5 =
    reduction ⟨B, B_mem⟩ * reduction ⟨B, B_mem⟩ * reduction ⟨A, A_mem⟩ * reduction ⟨B, B_mem⟩ *
      reduction ⟨B, B_mem⟩ := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, reduction_A, reduction_B, mul_fin_two, upper]
  decide

private theorem lower_five : lower 5 =
    reduction ⟨A, A_mem⟩ * reduction ⟨B, B_mem⟩ * reduction ⟨A, A_mem⟩ * reduction ⟨B, B_mem⟩ *
      reduction ⟨A, A_mem⟩ := by
  apply Subtype.ext
  simp only [SpecialLinearGroup.coe_mul, reduction_A, reduction_B, mul_fin_two, lower]
  decide

private theorem upper_mem (x : ZMod 7) : upper x ∈ reduction.range := by
  have h : upper x = upper 5 ^ (3 * x).val := by
    rw [upper_pow]
    congr 1
    revert x
    decide
  rw [h, upper_five]
  have hA : reduction ⟨A, A_mem⟩ ∈ reduction.range := ⟨_, rfl⟩
  have hB : reduction ⟨B, B_mem⟩ ∈ reduction.range := ⟨_, rfl⟩
  exact pow_mem (mul_mem (mul_mem (mul_mem (mul_mem hB hB) hA) hB) hB) _

private theorem lower_mem (x : ZMod 7) : lower x ∈ reduction.range := by
  have h : lower x = lower 5 ^ (3 * x).val := by
    rw [lower_pow]
    congr 1
    revert x
    decide
  rw [h, lower_five]
  have hA : reduction ⟨A, A_mem⟩ ∈ reduction.range := ⟨_, rfl⟩
  have hB : reduction ⟨B, B_mem⟩ ∈ reduction.range := ⟨_, rfl⟩
  exact pow_mem (mul_mem (mul_mem (mul_mem (mul_mem hA hB) hA) hB) hA) _

private theorem mem_range_of_ne_zero {g : SL(2, ZMod 7)} (hg : g 1 0 ≠ 0) :
    g ∈ reduction.range := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  have h : g = upper ((g 0 0 - 1) / g 1 0) * lower (g 1 0) * upper ((g 1 1 - 1) / g 1 0) := by
    apply Subtype.ext
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [upper, lower] <;> field_simp <;>
      first | ring1 | linear_combination -hdet
  rw [h]
  exact mul_mem (mul_mem (upper_mem _) (lower_mem _)) (upper_mem _)

/-- The reduction modulo seven is surjective onto `SL(2, ZMod 7)`. -/
theorem reduction_surjective : Function.Surjective reduction := by
  intro g
  change g ∈ reduction.range
  by_cases hg : g 1 0 = 0
  · have hdet := g.det_coe
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at hdet
    have h : (g * lower 1) 1 0 ≠ 0 := by
      have e : (g * lower 1) 1 0 = g 1 1 := by
        rw [SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
        simp [lower, hg]
      rw [e]
      exact right_ne_zero_of_mul_eq_one hdet
    have e : g = g * lower 1 * lower (-1) := by
      have e' : lower 1 * lower (-1) = 1 := by decide
      rw [mul_assoc, e', mul_one]
    rw [e]
    exact mul_mem (mem_range_of_ne_zero h) (lower_mem _)
  · exact mem_range_of_ne_zero hg

/-! ### The kernel -/

private theorem card_SL_two_seven : Nat.card SL(2, ZMod 7) = 336 := by
  rw [Matrix.card_SL_field]
  simp [Fin.prod_univ_two]

/-- The kernel of the reduction has index `336` in the triangle group. -/
theorem index_ker_reduction : reduction.ker.index = 336 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr reduction_surjective, Subgroup.card_top,
    card_SL_two_seven]

private theorem zpow_eq_one_of_reduction {g : triangleGroup} {n : ℕ} (hn : orderOf g.val = n)
    (hp : ∀ p : ℕ, p.Prime → p ∣ n → (reduction g).val ^ (n / p) ≠ 1) {j : ℤ}
    (hj : reduction g ^ j = 1) : g.val ^ j = 1 := by
  have hpow : reduction g ^ n = 1 := by
    rw [← map_pow]
    convert map_one reduction
    apply Subtype.ext
    rw [SubmonoidClass.coe_pow, ← hn, pow_orderOf_eq_one, OneMemClass.coe_one]
  have ho := orderOf_eq_of_pow_and_pow_div_prime hpow fun p hprime hdvd h =>
    hp p hprime hdvd (by rw [← SpecialLinearGroup.coe_pow, h, SpecialLinearGroup.coe_one])
  rw [← orderOf_dvd_iff_zpow_eq_one, ho, ← hn] at hj
  exact orderOf_dvd_iff_zpow_eq_one.mp hj

private theorem A_zpow_eq_one {j : ℤ} (hj : reduction ⟨A, A_mem⟩ ^ j = 1) : A ^ j = 1 := by
  refine zpow_eq_one_of_reduction (g := ⟨A, A_mem⟩) orderOf_A (fun p hp hd => ?_) hj
  have h2 : p = 2 := by
    rw [show 4 = 2 ^ 2 by norm_num] at hd
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)
  rw [h2, reduction_A]
  decide

private theorem B_zpow_eq_one {j : ℤ} (hj : reduction ⟨B, B_mem⟩ ^ j = 1) : B ^ j = 1 := by
  refine zpow_eq_one_of_reduction (g := ⟨B, B_mem⟩) orderOf_B (fun p hp hd => ?_) hj
  rw [show 6 = 2 * 3 by norm_num, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_three] at hd
  rw [reduction_B]
  obtain rfl | rfl := hd <;> decide

private theorem AB_zpow_eq_one {j : ℤ} (hj : reduction ⟨A * B, AB_mem⟩ ^ j = 1) :
    (A * B) ^ j = 1 := by
  refine zpow_eq_one_of_reduction (g := ⟨A * B, AB_mem⟩) orderOf_AB (fun p hp hd => ?_) hj
  rw [show 14 = 2 * 7 by norm_num, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp Nat.prime_two,
    Nat.prime_dvd_prime_iff_eq hp Nat.prime_seven] at hd
  have h : (reduction ⟨A * B, AB_mem⟩).val = !![3, 4; -4, 2] := by
    have e : (⟨A * B, AB_mem⟩ : triangleGroup) = ⟨A, A_mem⟩ * ⟨B, B_mem⟩ := Subtype.ext rfl
    rw [e, map_mul, SpecialLinearGroup.coe_mul, reduction_A, reduction_B, mul_fin_two]
    decide
  rw [h]
  obtain rfl | rfl := hd <;> decide

/-- The kernel of the reduction acts without fixed points on the upper half-plane: an element of
the kernel with a fixed point is the identity. -/
theorem eq_one_of_mem_ker_of_fixed {g : triangleGroup} (hg : g ∈ reduction.ker) {z : ℍ}
    (hfix : g.val • z = z) : g = 1 := by
  obtain ⟨k, hk, h⟩ := exists_conj_mem_zpowers g.prop hfix
  set k' : triangleGroup := ⟨k, hk⟩ with hk'
  have hker : reduction (k'⁻¹ * g * k') = 1 := by
    rw [map_mul, map_mul, MonoidHom.mem_ker.mp hg, mul_one, ← map_mul, inv_mul_cancel, map_one]
  have key {x : SL(2, ℝ)} (hx : x ∈ triangleGroup)
      (hone : ∀ j : ℤ, reduction ⟨x, hx⟩ ^ j = 1 → x ^ j = 1)
      (hmem : k⁻¹ * g.val * k ∈ Subgroup.zpowers x) : k⁻¹ * g.val * k = 1 := by
    obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem
    rw [← hj]
    apply hone
    rw [← map_zpow, ← hker]
    congr 1
    exact Subtype.ext hj
  have hconj : k⁻¹ * g.val * k = 1 := by
    rcases h with h | h | h
    · exact key A_mem (fun _ => A_zpow_eq_one) h
    · exact key B_mem (fun _ => B_zpow_eq_one) h
    · exact key AB_mem (fun _ => AB_zpow_eq_one) h
  apply Subtype.ext
  rw [mul_assoc, inv_mul_eq_one] at hconj
  exact (mul_eq_right.mp hconj.symm)

/-- Every nontrivial element of the kernel of the reduction is hyperbolic, with trace of absolute
value at least `lam ^ 2 - 1`. -/
theorem isHyperbolic_of_mem_ker {g : triangleGroup} (hg : g ∈ reduction.ker) (hne : g ≠ 1) :
    g.val.val.IsHyperbolic ∧ lam ^ 2 - 1 ≤ |g.val.val.trace| := by
  rcases trichotomy g.prop with (h | h) | ⟨h, -⟩ | h
  · exact absurd (Subtype.ext h) hne
  · exact absurd (eq_one_of_mem_ker_of_fixed hg (h.symm ▸ SL_neg_one_smul I)) hne
  · obtain ⟨z, hz⟩ := exists_fixed_of_isElliptic h
    exact absurd (eq_one_of_mem_ker_of_fixed hg hz) hne
  · exact h

/-- The kernel of the reduction is torsion-free. -/
theorem not_isOfFinOrder_of_mem_ker {g : triangleGroup} (hg : g ∈ reduction.ker) (hne : g ≠ 1) :
    ¬IsOfFinOrder g.val :=
  not_isOfFinOrder_of_isHyperbolic (isHyperbolic_of_mem_ker hg hne).1

/-! ### The projective version -/

/-- The composite of the reduction modulo seven with the projection to `PSL(2, ZMod 7)`. -/
def projectiveReduction : triangleGroup →* PSL(2, ZMod 7) :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ZMod 7))).comp reduction

/-- The triangle group maps onto `PSL(2, ZMod 7)`. -/
theorem projectiveReduction_surjective : Function.Surjective projectiveReduction :=
  (QuotientGroup.mk'_surjective _).comp reduction_surjective

/-- The kernel of the homomorphism onto `PSL(2, ZMod 7)` has index `168`. -/
theorem index_ker_projectiveReduction : projectiveReduction.ker.index = 168 := by
  have hcenter : Nat.card (Subgroup.center SL(2, ZMod 7)) = 2 := by
    have h : (Subgroup.center SL(2, ZMod 7) : Set SL(2, ZMod 7)) = {1, -1} := by
      ext g
      exact mem_center_iff_eq_one_or_neg_one
    rw [← SetLike.coe_sort_coe, h, Nat.card_coe_set_eq, Set.ncard_pair (by decide)]
  have hmul := Subgroup.card_mul_index (Subgroup.center SL(2, ZMod 7))
  rw [hcenter, card_SL_two_seven] at hmul
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr projectiveReduction_surjective,
    Subgroup.card_top]
  change (Subgroup.center SL(2, ZMod 7)).index = 168
  omega

end TriangleGroup237
