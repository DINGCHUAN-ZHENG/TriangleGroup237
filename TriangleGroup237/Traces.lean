/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import TriangleGroup237.Coordinates

/-!
# Small traces in the (2,3,7) triangle group

The trace of an element of the triangle group is an integral polynomial in `lam = 2 cos (π / 7)`.
At the other two real roots of the cubic polynomial of `lam` the norm form is positive definite,
so the value of the same polynomial there has absolute value at most two. Only finitely many
algebraic integers satisfy these bounds and have absolute value at most `5 / 2` at `lam`. They are
listed in `trace_classification`. The consequences are a gap above two, the systole of the trace,
and the absence of parabolic elements.
-/

@[expose] public section

noncomputable section

namespace TriangleGroup237

open Matrix Polynomial
open scoped MatrixGroups

/-! ### The other two roots -/

/-- The root `2 cos (3 π / 7)` of the cubic polynomial, written as `lam ^ 2 - lam - 1`. -/
theorem aeval_second_root : aeval (lam ^ 2 - lam - 1) cubic = 0 := by
  rw [aeval_cubic]
  linear_combination (lam ^ 3 - 2 * lam ^ 2 - lam + 1) * lam_cubic

/-- The root `2 cos (5 π / 7)` of the cubic polynomial, written as `2 - lam ^ 2`. -/
theorem aeval_third_root : aeval (2 - lam ^ 2) cubic = 0 := by
  rw [aeval_cubic]
  linear_combination (-lam ^ 3 - lam ^ 2 + 2 * lam + 1) * lam_cubic

private theorem second_root_sq : (lam ^ 2 - lam - 1) ^ 2 = 2 - lam := by
  linear_combination (lam - 1) * lam_cubic

private theorem third_root_sq : (2 - lam ^ 2) ^ 2 = 3 + lam - lam ^ 2 := by
  linear_combination (lam + 1) * lam_cubic

/-- The norm form of an element of the triangle group is one at every real root. -/
private theorem norm_eq_one {p : Coordinates} (hp : p.toReal.det = 1) {x : ℝ}
    (hx : aeval x cubic = 0) : aeval x p.norm = 1 := by
  have hdvd : cubic ∣ p.norm - 1 := by
    rw [← aeval_eq_zero_iff_dvd aeval_lam_cubic, map_sub, map_one, ← Coordinates.det_toReal, hp,
      sub_self]
  have := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hx
  rwa [map_sub, map_one, sub_eq_zero] at this

/-- The norm form as a sum of four squares, for `x ^ 2 ≤ 3`. -/
private theorem four_mul_norm (p : Coordinates) (x : ℝ) : 4 * aeval x p.norm =
    (aeval x p.trace) ^ 2 + (3 - x ^ 2) * (aeval x p.ab) ^ 2 +
      (2 * aeval x p.a - x * aeval x p.b + aeval x p.ab) ^ 2 +
      (3 - x ^ 2) * (aeval x p.b) ^ 2 := by
  simp only [Coordinates.norm, Coordinates.trace, map_add, map_sub, map_mul, map_pow, aeval_X,
    map_ofNat]
  ring

/-- At a root of the cubic with `x ^ 2 ≤ 3` the conjugate trace is bounded by two. -/
private theorem conjugate_trace_bound {p : Coordinates} (hp : p.toReal.det = 1) {x : ℝ}
    (hx : aeval x cubic = 0) (hx3 : x ^ 2 ≤ 3) : |aeval x p.trace| ≤ 2 := by
  have h := four_mul_norm p x
  rw [norm_eq_one hp hx] at h
  apply abs_le_of_sq_le_sq _ (by norm_num)
  nlinarith [mul_nonneg (sub_nonneg.mpr hx3) (sq_nonneg (aeval x p.ab)),
    mul_nonneg (sub_nonneg.mpr hx3) (sq_nonneg (aeval x p.b)),
    sq_nonneg (2 * aeval x p.a - x * aeval x p.b + aeval x p.ab)]

/-! ### Elements of trace two -/

/-- An element of the triangle group with trace two is the identity. The conjugate at the second
root has norm one and trace two for a positive definite form, hence it is trivial. -/
theorem eq_one_of_trace_eq_two {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) (htr : g.val.trace = 2) :
    g = 1 := by
  obtain ⟨p, hp⟩ := exists_coordinates hg
  have hdet : p.toReal.det = 1 := by rw [← hp, g.det_coe]
  set v := lam ^ 2 - lam - 1 with hv
  have hroot : aeval v cubic = 0 := aeval_second_root
  have hv3 : 0 < 3 - v ^ 2 := by
    rw [hv, second_root_sq]
    linarith [lt_lam]
  have htrace : aeval v p.trace = 2 := by
    have hdvd : cubic ∣ p.trace - 2 := by
      rw [← aeval_eq_zero_iff_dvd aeval_lam_cubic, map_sub, map_ofNat, ← Coordinates.trace_toReal,
        ← hp, htr, sub_self]
    have := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd hroot
    rwa [map_sub, map_ofNat, sub_eq_zero] at this
  have h := four_mul_norm p v
  rw [norm_eq_one hdet hroot, htrace] at h
  have hab : aeval v p.ab = 0 := by
    by_contra hne
    nlinarith [mul_pos hv3 (sq_pos_of_ne_zero hne), mul_nonneg hv3.le (sq_nonneg (aeval v p.b)),
      sq_nonneg (2 * aeval v p.a - v * aeval v p.b + aeval v p.ab)]
  have hb : aeval v p.b = 0 := by
    by_contra hne
    nlinarith [mul_pos hv3 (sq_pos_of_ne_zero hne), mul_nonneg hv3.le (sq_nonneg (aeval v p.ab)),
      sq_nonneg (2 * aeval v p.a - v * aeval v p.b + aeval v p.ab)]
  have ha : aeval v p.a = 0 := by
    rw [hab, hb] at h
    nlinarith [sq_nonneg (aeval v p.a)]
  have hone : aeval v p.one = 1 := by
    rw [Coordinates.trace, map_add, map_add, map_mul, map_mul, map_ofNat, hab, hb] at htrace
    linarith
  have hcong : p.Congruent .unit := by
    have key {u : ℤ[X]} (hu : aeval v u = 0) : cubic ∣ u := (aeval_eq_zero_iff_dvd hroot u).mp hu
    refine ⟨key ?_, ?_, ?_, ?_⟩
    · simp [Coordinates.unit, hone]
    all_goals
      rw [Coordinates.unit, sub_zero]
      exact key ‹_›
  apply Subtype.ext
  rw [hp, hcong.toReal_eq, Coordinates.toReal_unit, SpecialLinearGroup.coe_one]

/-! ### The finite search -/

/-- Reduction of an integral polynomial modulo the cubic polynomial, at its real roots. -/
private theorem exists_reduction (p : ℤ[X]) : ∃ c l s : ℤ, ∀ x : ℝ, aeval x cubic = 0 →
    aeval x p = c + l * x + s * x ^ 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨c, l, s, hp⟩ := hp
    obtain ⟨c', l', s', hq⟩ := hq
    refine ⟨c + c', l + l', s + s', fun x hx => ?_⟩
    rw [map_add, hp x hx, hq x hx]
    push_cast
    ring
  | monomial n a =>
    induction n with
    | zero => exact ⟨a, 0, 0, fun x _ => by simp⟩
    | succ n ih =>
      obtain ⟨c, l, s, h⟩ := ih
      refine ⟨-s, c + 2 * s, l + s, fun x hx => ?_⟩
      have hx' := hx
      rw [aeval_cubic] at hx'
      have hm : aeval x (monomial (n + 1) a) = aeval x (monomial n a) * x := by
        simp [aeval_monomial, pow_succ, mul_assoc]
      rw [hm, h x hx]
      push_cast
      linear_combination (s : ℝ) * hx'

/-- A linear combination with small coefficients bounds an integer. -/
private theorem int_abs_lt {n N : ℤ} {a b c P Q R P' Q' R' : ℝ}
    (h : 7 * (n : ℝ) = a * P + b * Q + c * R) (ha : |a| ≤ 5 / 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2)
    (hP : |P| ≤ P') (hQ : |Q| ≤ Q') (hR : |R| ≤ R')
    (hN : 5 / 2 * P' + 2 * Q' + 2 * R' < 7 * N) : |n| < N := by
  have h1 : |a * P| ≤ 5 / 2 * P' := abs_mul a P ▸ mul_le_mul ha hP (abs_nonneg _) (by norm_num)
  have h2 : |b * Q| ≤ 2 * Q' := abs_mul b Q ▸ mul_le_mul hb hQ (abs_nonneg _) (by norm_num)
  have h3 : |c * R| ≤ 2 * R' := abs_mul c R ▸ mul_le_mul hc hR (abs_nonneg _) (by norm_num)
  have h4 : 7 * |(n : ℝ)| < 7 * N := by
    calc 7 * |(n : ℝ)| = |a * P + b * Q + c * R| := by rw [← h, abs_mul, Nat.abs_ofNat]
      _ ≤ |a * P| + |b * Q| + |c * R| := abs_add_three _ _ _
      _ < 7 * N := by linarith
  exact_mod_cast lt_of_mul_lt_mul_left h4 (by norm_num : (0 : ℝ) ≤ 7)

/-- The bounds at the three roots confine the coefficients to a small box. The proof inverts the
Vandermonde matrix of the three roots, whose determinant is `7`. -/
private theorem coefficient_bounds {c l s : ℤ} (h₁ : |c + l * lam + s * lam ^ 2| ≤ 5 / 2)
    (h₂ : |c + l * (lam ^ 2 - lam - 1) + s * (2 - lam)| ≤ 2)
    (h₃ : |c + l * (2 - lam ^ 2) + s * (3 + lam - lam ^ 2)| ≤ 2) :
    |c| < 3 ∧ |l| < 2 ∧ |s| < 2 := by
  have b₁ := lt_lam
  have b₂ := lam_lt
  have b₃ := lt_lam_sq
  have b₄ := lam_sq_lt
  refine ⟨?_, ?_, ?_⟩
  · refine int_abs_lt (P := -3 * lam ^ 2 + lam + 7) (Q := lam ^ 2 + 2 * lam)
      (R := 2 * lam ^ 2 - 3 * lam) (P' := 0.95) (Q' := 6.9) (R' := 1.1) ?_ h₁ h₂ h₃ ?_ ?_ ?_ ?_
    · linear_combination (l * lam + 5 * s * lam) * lam_cubic
    all_goals first | (rw [abs_le]; constructor <;> linarith) | norm_num
  · refine int_abs_lt (P := -(lam ^ 2 - 2 * lam - 1)) (Q := 2 * lam ^ 2 - lam - 3)
      (R := -(lam ^ 2 + lam - 2)) (P' := 1.37) (Q' := 1.7) (R' := 3.06) ?_ h₁ h₂ h₃ ?_ ?_ ?_ ?_
    · linear_combination -3 * l * lam * lam_cubic
    all_goals first | (rw [abs_le]; constructor <;> linarith) | norm_num
  · refine int_abs_lt (P := 2 * lam ^ 2 - lam - 3) (Q := -(lam ^ 2 + lam - 2))
      (R := 1 + 2 * lam - lam ^ 2) (P' := 1.7) (Q' := 3.06) (R' := 1.37) ?_ h₁ h₂ h₃ ?_ ?_ ?_ ?_
    · linear_combination -3 * s * lam * lam_cubic
    all_goals first | (rw [abs_le]; constructor <;> linarith) | norm_num

/-- The algebraic integers that satisfy the three bounds, in coordinates. -/
private theorem finite_search {c l s : ℤ} (h₁ : |c + l * lam + s * lam ^ 2| ≤ 5 / 2)
    (h₂ : |c + l * (lam ^ 2 - lam - 1) + s * (2 - lam)| ≤ 2)
    (h₃ : |c + l * (2 - lam ^ 2) + s * (3 + lam - lam ^ 2)| ≤ 2) :
    (c, l, s) ∈ ({(0, 0, 0), (1, 0, 0), (-1, 0, 0), (2, 0, 0), (-2, 0, 0), (0, 1, 0), (0, -1, 0),
      (-1, -1, 1), (1, 1, -1), (-2, 0, 1), (2, 0, -1), (-1, 0, 1), (1, 0, -1)} :
      Finset (ℤ × ℤ × ℤ)) := by
  obtain ⟨hc, hl, hs⟩ := coefficient_bounds h₁ h₂ h₃
  rw [abs_lt] at hc hl hs
  obtain ⟨hc₁, hc₂⟩ := hc
  obtain ⟨hl₁, hl₂⟩ := hl
  obtain ⟨hs₁, hs₂⟩ := hs
  rw [abs_le] at h₁ h₂ h₃
  have b₁ := lt_lam
  have b₂ := lam_lt
  have b₃ := lt_lam_sq
  have b₄ := lam_sq_lt
  interval_cases l <;> interval_cases s <;> interval_cases c <;>
    first
    | decide
    | (exfalso
       push_cast at h₁ h₂ h₃
       linarith)

/-! ### Classification of small traces -/

/-- An element of the triangle group whose trace has absolute value at most `5 / 2` has one of the
seven listed traces up to sign. Numerically these are `0`, `0.445`, `1`, `1.247`, `1.802`, `2` and
`2.247`. -/
theorem trace_classification {g : SL(2, ℝ)} (hg : g ∈ triangleGroup)
    (htr : |g.val.trace| ≤ 5 / 2) :
    |g.val.trace| ∈ ({0, lam ^ 2 - lam - 1, 1, lam ^ 2 - 2, lam, 2, lam ^ 2 - 1} : Set ℝ) := by
  obtain ⟨p, hp⟩ := exists_coordinates hg
  have hdet : p.toReal.det = 1 := by rw [← hp, g.det_coe]
  obtain ⟨c, l, s, hcls⟩ := exists_reduction p.trace
  have h₁ : g.val.trace = c + l * lam + s * lam ^ 2 := by
    rw [hp, Coordinates.trace_toReal, hcls _ aeval_lam_cubic]
  have h₂ := conjugate_trace_bound hdet aeval_second_root
    (by rw [second_root_sq]; linarith [lam_pos])
  have h₃ := conjugate_trace_bound hdet aeval_third_root
    (by rw [third_root_sq]; linarith [lam_lt, lt_lam_sq])
  rw [hcls _ aeval_second_root, second_root_sq] at h₂
  rw [hcls _ aeval_third_root, third_root_sq] at h₃
  rw [h₁] at htr ⊢
  have hmem := finite_search htr h₂ h₃
  have b₁ := lt_lam
  have b₂ := lam_lt
  have b₃ := lt_lam_sq
  have b₄ := lam_sq_lt
  have e₁ : |lam ^ 2 - lam - 1| = lam ^ 2 - lam - 1 := abs_of_pos (by linarith)
  have e₂ : |lam ^ 2 - 2| = lam ^ 2 - 2 := abs_of_pos (by linarith)
  have e₃ : |lam ^ 2 - 1| = lam ^ 2 - 1 := abs_of_pos (by linarith)
  have e₄ : |lam| = lam := abs_of_pos lam_pos
  have neg {x y r : ℝ} (hxy : x = -y) (hy : |y| = r) : |x| = r := by rw [hxy, abs_neg, hy]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hmem with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp [e₄]
  · simp [e₄]
  · right; left
    rw [← e₁]
    congr 1
    push_cast
    ring
  · right; left
    refine neg ?_ e₁
    push_cast
    ring
  · right; right; right; left
    rw [← e₂]
    congr 1
    push_cast
    ring
  · right; right; right; left
    refine neg ?_ e₂
    push_cast
    ring
  · right; right; right; right; right; right
    rw [← e₃]
    congr 1
    push_cast
    ring
  · right; right; right; right; right; right
    refine neg ?_ e₃
    push_cast
    ring

/-- The trace gap above two: no element of the triangle group has trace of absolute value strictly
between `2` and `lam ^ 2 - 1`. -/
theorem trace_gap {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) (htr : 2 < |g.val.trace|) :
    lam ^ 2 - 1 ≤ |g.val.trace| := by
  by_contra! h
  have hmem := trace_classification hg (by linarith [lam_sq_lt])
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h' | h' | h' | h' | h' | h' | h' <;>
    linarith [lt_lam, lam_lt, lt_lam_sq, lam_sq_lt]

/-- The commutator of `A * B` and `A` belongs to the triangle group. -/
theorem commutator_mem : (A * B) * A * (A * B)⁻¹ * A⁻¹ ∈ triangleGroup :=
  mul_mem (mul_mem (mul_mem AB_mem A_mem) (inv_mem AB_mem)) (inv_mem A_mem)

/-- The commutator of `A * B` and `A` attains the bound of the trace gap. -/
theorem trace_commutator : ((A * B) * A * (A * B)⁻¹ * A⁻¹).val.trace = lam ^ 2 - 1 := by
  rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_inv, coe_AB, A]
  simp only [adjugate_fin_two_of, Matrix.mul_fin_two, trace_fin_two_of]
  linear_combination (rootPlus + rootMinus + lam) * rootPlus_add_rootMinus -
    2 * rootPlus_mul_rootMinus

/-- All seven values in `trace_classification` occur. They are attained by `A`, `(A * B) ^ 3`, `B`,
`(A * B) ^ 2`, `A * B`, `1` and the commutator of `A * B` and `A`. -/
theorem exists_abs_trace_eq {x : ℝ}
    (hx : x ∈ ({0, lam ^ 2 - lam - 1, 1, lam ^ 2 - 2, lam, 2, lam ^ 2 - 1} : Set ℝ)) :
    ∃ g ∈ triangleGroup, |g.val.trace| = x := by
  have h₁ := lt_lam
  have h₂ := lam_lt
  have h₃ := lt_lam_sq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨A, A_mem, by rw [trace_A, abs_zero]⟩
  · refine ⟨(A * B) ^ 3, pow_mem AB_mem 3, ?_⟩
    have h : ((A * B) ^ 3).val.trace = lam ^ 2 - lam - 1 := by
      rw [SpecialLinearGroup.coe_pow, coe_AB_cube, trace_sub, trace_smul, trace_smul, trace_AB,
        trace_one, smul_eq_mul, smul_eq_mul, Fintype.card_fin]
      push_cast
      linear_combination lam_cubic
    rw [h]
    exact abs_of_pos (by linarith)
  · exact ⟨B, B_mem, by rw [trace_B, abs_one]⟩
  · refine ⟨(A * B) ^ 2, pow_mem AB_mem 2, ?_⟩
    have h : ((A * B) ^ 2).val.trace = lam ^ 2 - 2 := by
      rw [SpecialLinearGroup.coe_pow, coe_sq_eq, trace_sub, trace_smul, trace_AB, trace_one,
        smul_eq_mul, Fintype.card_fin]
      push_cast
      ring
    rw [h]
    exact abs_of_pos (by linarith)
  · exact ⟨A * B, AB_mem, by rw [trace_AB, abs_of_pos lam_pos]⟩
  · exact ⟨1, one_mem _, by norm_num⟩
  · refine ⟨(A * B) * A * (A * B)⁻¹ * A⁻¹, commutator_mem, ?_⟩
    rw [trace_commutator]
    exact abs_of_pos (by linarith)

/-- The only elements of the triangle group with trace `2` or `-2` are `1` and `-1`. -/
theorem eq_one_or_eq_neg_one_of_abs_trace_eq_two {g : SL(2, ℝ)} (hg : g ∈ triangleGroup)
    (htr : |g.val.trace| = 2) : g = 1 ∨ g = -1 := by
  rcases (abs_eq zero_le_two).mp htr with h | h
  · exact Or.inl (eq_one_of_trace_eq_two hg h)
  · right
    rw [← neg_eq_iff_eq_neg]
    apply eq_one_of_trace_eq_two (neg_mem_triangleGroup hg)
    rw [SpecialLinearGroup.coe_neg, trace_neg, h, neg_neg]

/-- The triangle group contains no parabolic matrix, in the sense of `Matrix.IsParabolic`. -/
theorem not_isParabolic {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) : ¬g.val.IsParabolic := by
  rintro ⟨hscalar, hdiscr⟩
  rw [discr_fin_two, g.det_coe] at hdiscr
  have htr : |g.val.trace| = 2 := by
    rw [abs_eq zero_le_two, ← sq_eq_sq_iff_eq_or_eq_neg]
    linarith
  rcases eq_one_or_eq_neg_one_of_abs_trace_eq_two hg htr with rfl | rfl
  · exact hscalar ⟨1, by simp⟩
  · exact hscalar ⟨-1, by rw [map_neg, map_one, SpecialLinearGroup.coe_neg,
      SpecialLinearGroup.coe_one]⟩

end TriangleGroup237
