/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import TriangleGroup237.Polar
public import TriangleGroup237.Traces
public import TriangleGroup237.Vertices

/-!
# Displacement and the systole

For every `g : SL(2, ℝ)` and `z : ℍ` we have `|tr g| ≤ 2 cosh (dist z (g • z) / 2)`. Together with
the trace gap this bounds the displacement of the hyperbolic elements of the triangle group from
below. The commutator of `A * B` and `A` attains the bound at the point `i`.
-/

@[expose] public section

namespace TriangleGroup237

open Matrix UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

/-- The displacement of `z` under `g` in terms of the trace of `g`. The second square vanishes
precisely on the axis of a hyperbolic element. -/
theorem four_mul_cosh_half_dist_sq (g : SL(2, ℝ)) (z : ℍ) :
    4 * Real.cosh (dist z (g • z) / 2) ^ 2 = g.val.trace ^ 2 +
      ((g 1 0 * (z.re ^ 2 + z.im ^ 2) + (g 1 1 - g 0 0) * z.re - g 0 1) / z.im) ^ 2 := by
  have hdet := g.det_coe
  rw [det_fin_two] at hdet
  have hz := z.im_ne_zero
  have hcosh : 4 * Real.cosh (dist z (g • z) / 2) ^ 2 = 2 * Real.cosh (dist z (g • z)) + 2 := by
    have h := Real.cosh_two_mul (dist z (g • z) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, Real.sinh_sq] at h
    linarith
  have hd := denom_ne_zero g z
  have hn : Complex.normSq (denom g z) ≠ 0 := Complex.normSq_eq_zero.not.mpr hd
  have hdist : dist (z : ℂ) ((g • z : ℍ) : ℂ) ^ 2 =
      Complex.normSq ((z : ℂ) * denom g z - (g 0 0 * z + g 0 1)) /
        Complex.normSq (denom g z) := by
    rw [Complex.dist_eq, ← Complex.normSq_eq_norm_sq, coe_smul_eq, ← Complex.normSq_div]
    congr 1
    field_simp
  have hN : Complex.normSq ((z : ℂ) * denom g z - (g 0 0 * z + g 0 1)) =
      (g 1 0 * (z.re ^ 2 - z.im ^ 2) + (g 1 1 - g 0 0) * z.re - g 0 1) ^ 2 +
        (z.im * (2 * g 1 0 * z.re + g 1 1 - g 0 0)) ^ 2 := by
    change Complex.normSq ((z : ℂ) * (g 1 0 * (z : ℂ) + g 1 1) - (g 0 0 * z + g 0 1)) = _
    rw [Complex.normSq_apply]
    simp
    ring
  rw [hcosh, cosh_dist, hdist, im_smul_eq, trace_fin_two, hN]
  field_simp
  linear_combination -4 * z.im ^ 2 * hdet

/-- The trace of an element of `SL(2, ℝ)` is bounded by its displacement at every point. -/
theorem abs_trace_le_two_mul_cosh (g : SL(2, ℝ)) (z : ℍ) :
    |g.val.trace| ≤ 2 * Real.cosh (dist z (g • z) / 2) := by
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, four_mul_cosh_half_dist_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The systole: an element of the triangle group whose trace has absolute value greater than two
moves every point of the upper half-plane by a distance `d` with
`lam ^ 2 - 1 ≤ 2 * cosh (d / 2)`, that is, by at least `2 arcosh ((lam ^ 2 - 1) / 2)`,
approximately `0.984`. -/
theorem le_two_mul_cosh_half_dist {g : SL(2, ℝ)} (hg : g ∈ triangleGroup)
    (htr : 2 < |g.val.trace|) (z : ℍ) :
    lam ^ 2 - 1 ≤ 2 * Real.cosh (dist z (g • z) / 2) :=
  (trace_gap hg htr).trans (abs_trace_le_two_mul_cosh g z)

/-- The commutator of `A * B` and `A` attains the systole at the point `i`. -/
theorem two_mul_cosh_half_dist_commutator :
    2 * Real.cosh (dist vertexA (((A * B) * A * (A * B)⁻¹ * A⁻¹) • vertexA) / 2) =
      lam ^ 2 - 1 := by
  have h := four_mul_cosh_half_dist_sq ((A * B) * A * (A * B)⁻¹ * A⁻¹) vertexA
  have hmat : ((A * B) * A * (A * B)⁻¹ * A⁻¹).val =
      !![rootMinus ^ 2 + 1 / 4, (rootPlus - rootMinus) / 2;
        (rootPlus - rootMinus) / 2, rootPlus ^ 2 + 1 / 4] := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.coe_inv, SpecialLinearGroup.coe_inv, coe_AB, A]
    simp only [adjugate_fin_two_of, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have haxis : (rootPlus - rootMinus) / 2 * (vertexA.re ^ 2 + vertexA.im ^ 2) +
      (rootPlus ^ 2 + 1 / 4 - (rootMinus ^ 2 + 1 / 4)) * vertexA.re -
        (rootPlus - rootMinus) / 2 = 0 := by
    rw [I_re, I_im]
    ring
  rw [trace_commutator, hmat] at h
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one] at h
  rw [haxis, zero_div] at h
  rw [← sq_eq_sq₀ (by positivity) (by linarith [lt_lam_sq])]
  linear_combination h

end TriangleGroup237
