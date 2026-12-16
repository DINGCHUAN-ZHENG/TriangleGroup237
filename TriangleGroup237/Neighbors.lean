/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import TriangleGroup237.Traces
public import TriangleGroup237.Vertices

/-!
# The orbit of the vertex of order seven

We determine the points of the orbit of `vertexC` that are closest to `vertexC`. The commutator of
`A * B` with an element `g` has trace `lam ^ 2 / 2 + (4 - lam ^ 2) / 2 * cosh (dist c (g • c))`
with `c = vertexC`, so the classification of small traces becomes a gap for distances. The closest
points are the seven rotates `neighbor k` of `A • vertexC`.
-/

@[expose] public section

noncomputable section

namespace TriangleGroup237

open Matrix UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

/-! ### The distance gap -/

private theorem four_sub_pos : 0 < 4 - lam ^ 2 := by linarith [lam_sq_lt]

private theorem denom_AB_re : (denom (A * B : SL(2, ℝ)) vertexC).re = lam / 2 := by
  rw [denom_AB, Complex.exp_ofReal_mul_I_re, Real.cos_neg, lam,
    mul_div_cancel_left₀ _ two_ne_zero]

private theorem denom_AB_im : (denom (A * B : SL(2, ℝ)) vertexC).im = -(vertexC.im / 2) := by
  rw [denom_AB, Complex.exp_ofReal_mul_I_im, Real.sin_neg, vertexC_im,
    mul_div_cancel_left₀ _ two_ne_zero]

/-- The trace of the commutator of `A * B` and `g` in terms of the distance between `vertexC` and
its image under `g`. -/
theorem trace_commutator_AB (g : SL(2, ℝ)) : ((A * B) * g * (A * B)⁻¹ * g⁻¹).val.trace =
    lam ^ 2 / 2 + (4 - lam ^ 2) / 2 * Real.cosh (dist vertexC (g • vertexC)) := by
  rw [trace_commutator_of_fixed AB_smul_vertexC, denom_AB_re, denom_AB_im]
  linear_combination Real.cosh (dist vertexC (g • vertexC)) / 2 * vertexC_im_sq

/-- The distance gap: if an element `g` of the triangle group moves `vertexC`, then it moves it
either by exactly the same distance as `A` does, or by a definitely larger distance. -/
theorem dist_vertexC_gap {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) (hne : g • vertexC ≠ vertexC) :
    dist vertexC (g • vertexC) = dist vertexC (A • vertexC) ∨
      (5 - lam ^ 2) / (4 - lam ^ 2) < Real.cosh (dist vertexC (g • vertexC)) := by
  set D := Real.cosh (dist vertexC (g • vertexC)) with hD
  have hpos := four_sub_pos
  have h1 : 1 < D := Real.one_lt_cosh.mpr (dist_ne_zero.mpr hne.symm)
  by_cases hsmall : D ≤ (5 - lam ^ 2) / (4 - lam ^ 2)
  · left
    rw [le_div_iff₀ hpos] at hsmall
    have htr := trace_commutator_AB g
    rw [← hD] at htr
    have hmem : (A * B) * g * (A * B)⁻¹ * g⁻¹ ∈ triangleGroup :=
      mul_mem (mul_mem (mul_mem AB_mem hg) (inv_mem AB_mem)) (inv_mem hg)
    have hgt : 2 < ((A * B) * g * (A * B)⁻¹ * g⁻¹).val.trace := by
      rw [htr]
      nlinarith
    have habs := abs_of_pos (two_pos.trans hgt)
    have hclass := trace_classification hmem (by rw [habs, htr]; linarith)
    simp only [habs, Set.mem_insert_iff, Set.mem_singleton_iff] at hclass
    have hval : ((A * B) * g * (A * B)⁻¹ * g⁻¹).val.trace = lam ^ 2 - 1 := by
      rcases hclass with h | h | h | h | h | h | h <;>
        linarith [lt_lam, lam_lt, lt_lam_sq, lam_sq_lt]
    apply Real.cosh_strictMonoOn.injOn dist_nonneg dist_nonneg
    rw [cosh_dist_vertexC_A, ← hD, eq_div_iff hpos.ne']
    linarith
  · exact Or.inr (not_le.mp hsmall)

/-- The element `A` moves `vertexC` by the minimal nonzero distance in the orbit. -/
theorem dist_vertexC_A_le {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) (hne : g • vertexC ≠ vertexC) :
    dist vertexC (A • vertexC) ≤ dist vertexC (g • vertexC) := by
  rcases dist_vertexC_gap hg hne with h | h
  · exact h.ge
  · apply (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mp
    rw [cosh_dist_vertexC_A]
    exact (div_le_div_of_nonneg_right (by linarith [lam_sq_lt]) four_sub_pos.le).trans h.le

/-! ### Rotation by multiples of `2 π / 7` -/

/-- The polar coordinate at `vertexC` turns by `2 π k / 7` under `(A * B) ^ k`. -/
theorem polar_AB_zpow_smul (k : ℤ) (z : ℍ) : polar vertexC ((A * B) ^ k • z) =
    polar vertexC z * Complex.exp (k * (2 * (Real.pi / 7) : ℝ) * Complex.I) := by
  rw [polar_smul_of_fixed (zpow_smul_of_fixed AB_smul_vertexC k),
    denom_zpow_of_fixed AB_smul_vertexC, denom_AB, ← Complex.exp_int_mul, ← Complex.exp_conj,
    ← Complex.exp_nat_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
  congr 2
  push_cast
  ring

/-- Given two points, one of the rotates of the second has a direction at `vertexC` within the
angle `π / 7` of the direction of the first. -/
theorem exists_rotate_near (z w : ℍ) : ∃ k : ℤ,
    ‖polar vertexC z‖ * ‖polar vertexC w‖ * (lam / 2) ≤
      (polar vertexC z * conj (polar vertexC ((A * B) ^ k • w))).re := by
  have hπ := Real.pi_pos
  obtain ⟨k, d, hd, hk⟩ := exists_rotation_near (φ := 2 * (Real.pi / 7)) (by positivity)
    (polar vertexC z * conj (polar vertexC w))
  refine ⟨-k, ?_⟩
  have e : polar vertexC z * conj (polar vertexC ((A * B) ^ (-k) • w)) =
      ‖polar vertexC z * conj (polar vertexC w)‖ * Complex.exp (d * Complex.I) := by
    rw [← hk, polar_AB_zpow_smul, map_mul, ← mul_assoc, ← Complex.exp_conj, map_mul, map_mul,
      Complex.conj_ofReal, Complex.conj_I, map_intCast]
    congr 2
    push_cast
    ring
  have hcos : lam / 2 ≤ Real.cos d := by
    rw [lam, mul_div_cancel_left₀ _ two_ne_zero, ← Real.cos_abs d]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg d) (by linarith) (by linarith)
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_left hcos (by positivity)

/-! ### The seven neighbours -/

/-- The rotates of `A • vertexC` about `vertexC`. There are seven of them, see `neighbor_eq_iff`. -/
def neighbor (k : ℤ) : ℍ := (A * B) ^ k • A • vertexC

/-- All neighbours have the same distance from `vertexC`. -/
theorem dist_neighbor (k : ℤ) : dist vertexC (neighbor k) = dist vertexC (A • vertexC) := by
  have h := dist_smul ((A * B) ^ k) vertexC (A • vertexC)
  rwa [zpow_smul_of_fixed AB_smul_vertexC] at h

/-- A neighbour is the image of `vertexC` under an element of the triangle group. -/
theorem neighbor_eq_smul (k : ℤ) : neighbor k = ((A * B) ^ k * A) • vertexC := by
  rw [neighbor, mul_smul]

/-- The element carrying `vertexC` to a neighbour belongs to the triangle group. -/
theorem AB_zpow_mul_A_mem (k : ℤ) : (A * B) ^ k * A ∈ triangleGroup :=
  mul_mem (zpow_mem AB_mem k) A_mem

private theorem one_lt_cosh_neighbor : 1 < Real.cosh (dist vertexC (A • vertexC)) := by
  rw [cosh_dist_vertexC_A, one_lt_div four_sub_pos]
  linarith [lt_lam_sq]

/-- Neighbours are different from `vertexC`. -/
theorem neighbor_ne (k : ℤ) : neighbor k ≠ vertexC := by
  intro h
  have h1 := one_lt_cosh_neighbor
  rw [← dist_neighbor k, h, dist_self, Real.cosh_zero] at h1
  exact lt_irrefl _ h1

private theorem polar_neighbor_zero_ne : polar vertexC (A • vertexC) ≠ 0 := by
  intro h
  have h1 := norm_polar_sq vertexC (A • vertexC)
  have h2 := one_lt_cosh_neighbor
  rw [h, norm_zero] at h1
  nlinarith

/-- Two neighbours coincide if and only if their indices agree modulo seven. -/
theorem neighbor_eq_iff {j k : ℤ} : neighbor j = neighbor k ↔ (7 : ℤ) ∣ j - k := by
  constructor
  · intro h
    have hp := congrArg (polar vertexC) h
    rw [neighbor, neighbor, polar_AB_zpow_smul, polar_AB_zpow_smul] at hp
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (mul_left_cancel₀ polar_neighbor_zero_ne hp)
    refine ⟨n, ?_⟩
    have hI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have hC : ((j - k : ℤ) : ℂ) = ((7 * n : ℤ) : ℂ) := by
      apply mul_right_cancel₀ hI
      push_cast at hn ⊢
      linear_combination 7 * hn
    exact_mod_cast hC
  · rintro ⟨n, hn⟩
    have hj : (A * B) ^ j = (A * B) ^ k * (-1) ^ n := by
      rw [show j = k + 7 * n by linarith, zpow_add, zpow_mul]
      congr 2
      exact_mod_cast AB_pow_seven
    rw [neighbor, neighbor, hj, mul_smul, zpow_smul_of_fixed (SL_neg_one_smul _)]

/-- Every orbit point at the minimal distance from `vertexC` is one of the neighbours. -/
theorem exists_eq_neighbor {g : SL(2, ℝ)} (hg : g ∈ triangleGroup)
    (hdist : dist vertexC (g • vertexC) = dist vertexC (A • vertexC)) :
    ∃ k : ℤ, g • vertexC = neighbor k := by
  obtain ⟨k, hk⟩ := exists_rotate_near (g • vertexC) (A • vertexC)
  refine ⟨k, ?_⟩
  by_contra hne
  have hmem : g⁻¹ * ((A * B) ^ k * A) ∈ triangleGroup :=
    mul_mem (inv_mem hg) (AB_zpow_mul_A_mem k)
  have hsmul : (g⁻¹ * ((A * B) ^ k * A)) • vertexC = g⁻¹ • neighbor k := by
    rw [mul_smul, ← neighbor_eq_smul]
  have hle := dist_vertexC_A_le hmem (by
    rw [hsmul, Ne, inv_smul_eq_iff]
    exact fun h => hne h.symm)
  have hiso := dist_smul g vertexC (g⁻¹ • neighbor k)
  rw [smul_inv_smul] at hiso
  rw [hsmul, ← hiso] at hle
  have hcosh := (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mpr hle
  have hgt := one_lt_cosh_neighbor
  have hsq := norm_polar_sq vertexC (A • vertexC)
  have hnorm : ‖polar vertexC (g • vertexC)‖ = ‖polar vertexC (A • vertexC)‖ := by
    rw [norm_polar, norm_polar, hdist]
  rw [cosh_dist_eq_sub_polar vertexC _ (neighbor k), dist_neighbor, hdist] at hcosh
  rw [hnorm, ← pow_two, hsq] at hk
  change _ ≤ (polar vertexC (g • vertexC) * conj (polar vertexC (neighbor k))).re at hk
  set D := Real.cosh (dist vertexC (A • vertexC)) with hD
  have hval : D * (4 - lam ^ 2) = lam ^ 2 - 2 := by
    rw [hD, cosh_dist_vertexC_A, div_mul_cancel₀ _ four_sub_pos.ne']
  have hupper : (D + 1) * (lam / 2) ≤ D := by
    have : (D - 1) * ((D + 1) * (lam / 2)) ≤ (D - 1) * D := by linarith
    exact le_of_mul_le_mul_left this (by linarith)
  have hmul := mul_le_mul_of_nonneg_right hupper four_sub_pos.le
  have hlin : lam ≤ lam ^ 2 - 2 := by linear_combination hmul + (1 - lam / 2) * hval
  linarith [lam_sq_lt, lt_lam]

end TriangleGroup237
