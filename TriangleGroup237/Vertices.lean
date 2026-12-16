/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import TriangleGroup237.Generators
public import TriangleGroup237.Polar

/-!
# The three vertices

The generators `A`, `B` and their product `A * B` act on the upper half-plane as rotations about
explicit points `vertexA = i`, `vertexB` and `vertexC`. We compute their rotation factors
`denom g z`, which are `exp (-π i / 2)`, `exp (π i / 3)` and `exp (-π i / 7)`. The polar coordinates
at the three points are therefore turned by the angles `π`, `-2 π / 3` and `2 π / 7`, see
`polar_A_smul`, `polar_B_smul` and `polar_AB_smul`.
-/

@[expose] public section

noncomputable section

namespace TriangleGroup237

open Matrix UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

/-- The square of `2 sin (π / 7)`. -/
theorem two_sin_sq : (2 * Real.sin (Real.pi / 7)) ^ 2 = 4 - lam ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 7)
  unfold lam
  linear_combination 4 * h

/-- The number `2 sin (π / 7)` is positive. -/
theorem two_sin_pos : 0 < 2 * Real.sin (Real.pi / 7) :=
  mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))

/-- The larger root `rootPlus` is positive. -/
theorem rootPlus_pos : 0 < rootPlus := rootMinus_pos.trans rootMinus_lt_rootPlus

/-- The fixed point of `A`, the imaginary unit. -/
abbrev vertexA : ℍ := I

/-- The fixed point of `B`, on the imaginary axis at height `2 * rootPlus / √3`. -/
def vertexB : ℍ :=
  ⟨⟨0, 2 * rootPlus / √3⟩, div_pos (mul_pos two_pos rootPlus_pos) (Real.sqrt_pos.mpr three_pos)⟩

/-- The fixed point of `A * B`, the point of the unit circle with imaginary part
`2 sin (π / 7)`. -/
def vertexC : ℍ := ⟨⟨√(lam ^ 2 - 3), 2 * Real.sin (Real.pi / 7)⟩, two_sin_pos⟩

/-- The real part of `vertexC`. -/
theorem vertexC_re : vertexC.re = √(lam ^ 2 - 3) := rfl

/-- The imaginary part of `vertexC`. -/
theorem vertexC_im : vertexC.im = 2 * Real.sin (Real.pi / 7) := rfl

/-- The real part of `vertexC` is positive. -/
theorem vertexC_re_pos : 0 < vertexC.re := by
  rw [vertexC_re]
  exact Real.sqrt_pos.mpr (by linarith [lt_lam_sq])

/-- The square of the real part of `vertexC`. -/
theorem vertexC_re_sq : vertexC.re ^ 2 = lam ^ 2 - 3 := by
  rw [vertexC_re, Real.sq_sqrt (by linarith [lt_lam_sq])]

/-- The square of the imaginary part of `vertexC`. -/
theorem vertexC_im_sq : vertexC.im ^ 2 = 4 - lam ^ 2 := by
  rw [vertexC_im, two_sin_sq]

/-- The point `vertexC` lies on the unit circle. -/
theorem vertexC_normSq : vertexC.re ^ 2 + vertexC.im ^ 2 = 1 := by
  rw [vertexC_re_sq, vertexC_im_sq]
  ring

/-! ### Fixed points and rotation factors -/

/-- The generator `A` fixes `i`. -/
theorem A_smul_vertexA : A • vertexA = vertexA := by
  ext1
  rw [coe_smul_eq, div_eq_iff (denom_ne_zero A vertexA)]
  change _ = _ * (((A 1 0 : ℝ) : ℂ) * _ + ((A 1 1 : ℝ) : ℂ))
  simp [A]

/-- The rotation factor of `A` at `i`. -/
theorem denom_A : denom A vertexA = Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  change ((A 1 0 : ℝ) : ℂ) * _ + ((A 1 1 : ℝ) : ℂ) = _
  simp [A]

private theorem rootMinus_mul_height : rootMinus * (2 * rootPlus / √3) = √3 / 2 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h3 : √3 ≠ 0 := by positivity
  field_simp
  linear_combination 4 * rootPlus_mul_rootMinus - h

/-- The imaginary part `h` of `vertexB` satisfies `rootMinus * h = √3 / 2`. -/
theorem rootMinus_mul_vertexB_im : rootMinus * vertexB.im = √3 / 2 := rootMinus_mul_height

/-- The imaginary part `h` of `vertexB` satisfies `rootMinus * h ^ 2 = rootPlus`. -/
theorem rootMinus_mul_vertexB_im_sq : rootMinus * vertexB.im ^ 2 = rootPlus := by
  have h3 : √3 ≠ 0 := by positivity
  rw [pow_two, ← mul_assoc, rootMinus_mul_vertexB_im]
  change √3 / 2 * (2 * rootPlus / √3) = rootPlus
  field_simp

/-- The rotation factor of `B` at its fixed point. -/
theorem denom_B : denom B vertexB = Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  change ((B 1 0 : ℝ) : ℂ) * _ + ((B 1 1 : ℝ) : ℂ) = _
  apply Complex.ext <;> simp [B, vertexB, rootMinus_mul_height]

/-- The generator `B` fixes `vertexB`. -/
theorem B_smul_vertexB : B • vertexB = vertexB := by
  ext1
  rw [coe_smul_eq, div_eq_iff (denom_ne_zero B vertexB)]
  change _ = _ * (((B 1 0 : ℝ) : ℂ) * _ + ((B 1 1 : ℝ) : ℂ))
  have h : rootMinus * (2 * rootPlus / √3) ^ 2 = rootPlus := rootMinus_mul_vertexB_im_sq
  apply Complex.ext <;> simp [B, vertexB]
  · linear_combination -h
  · ring

/-- The rotation factor of `A * B` at its fixed point. -/
theorem denom_AB : denom (A * B : SL(2, ℝ)) vertexC =
    Complex.exp ((-(Real.pi / 7) : ℝ) * Complex.I) := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  change (((A * B).val 1 0 : ℝ) : ℂ) * _ + (((A * B).val 1 1 : ℝ) : ℂ) = _
  have hcos : Real.cos (Real.pi / 7) = lam / 2 := by rw [lam, mul_div_cancel_left₀ _ two_ne_zero]
  have hsin : Real.sin (Real.pi / 7) = vertexC.im / 2 := by
    rw [vertexC_im, mul_div_cancel_left₀ _ two_ne_zero]
  have hx : vertexC.re = rootPlus - rootMinus := rootPlus_sub_rootMinus.symm
  rw [coe_AB, hcos, hsin]
  apply Complex.ext
  · simp
    linear_combination -hx / 2 + rootPlus_add_rootMinus / 2
  · simp
    ring

/-- The product `A * B` fixes `vertexC`. -/
theorem AB_smul_vertexC : (A * B) • vertexC = vertexC := by
  ext1
  rw [coe_smul_eq, div_eq_iff (denom_ne_zero (A * B : SL(2, ℝ)) vertexC)]
  change _ = _ * (((A * B).val 1 0 : ℝ) * _ + ((A * B).val 1 1 : ℝ) : ℂ)
  have h := vertexC_normSq
  have hx : vertexC.re = rootPlus - rootMinus := rootPlus_sub_rootMinus.symm
  rw [coe_AB]
  apply Complex.ext
  · simp
    linear_combination -h / 2 + vertexC.re * hx
  · simp
    linear_combination vertexC.im * hx

/-- If `g` fixes `o` with rotation factor `exp (t i)`, then it turns the polar coordinate at `o` by
the angle `-2 t`. -/
theorem polar_smul_of_denom_eq {g : SL(2, ℝ)} {o : ℍ} (hg : g • o = o) {t : ℝ}
    (ht : denom g o = Complex.exp (t * Complex.I)) (z : ℍ) :
    polar o (g • z) = polar o z * Complex.exp ((-2 * t : ℝ) * Complex.I) := by
  rw [polar_smul_of_fixed hg, ht, ← Complex.exp_conj, ← Complex.exp_nat_mul, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- The generator `A` is the rotation about `vertexA` by the angle `π`. -/
theorem polar_A_smul (z : ℍ) : polar vertexA (A • z) = -polar vertexA z := by
  rw [polar_smul_of_denom_eq A_smul_vertexA denom_A, show -2 * -(Real.pi / 2) = Real.pi by ring,
    Complex.exp_pi_mul_I, mul_neg_one]

/-- The generator `B` is the rotation about `vertexB` by the angle `-2 π / 3`. -/
theorem polar_B_smul (z : ℍ) : polar vertexB (B • z) =
    polar vertexB z * Complex.exp ((-(2 * Real.pi / 3) : ℝ) * Complex.I) := by
  rw [polar_smul_of_denom_eq B_smul_vertexB denom_B,
    show -2 * (Real.pi / 3) = -(2 * Real.pi / 3) by ring]

/-- The product `A * B` is the rotation about `vertexC` by the angle `2 π / 7`. -/
theorem polar_AB_smul (z : ℍ) : polar vertexC ((A * B) • z) =
    polar vertexC z * Complex.exp ((2 * Real.pi / 7 : ℝ) * Complex.I) := by
  rw [polar_smul_of_denom_eq AB_smul_vertexC denom_AB,
    show -2 * -(Real.pi / 7) = 2 * Real.pi / 7 by ring]

private theorem coe_A_smul_vertexC : ((A • vertexC : ℍ) : ℂ) = ⟨-vertexC.re, vertexC.im⟩ := by
  have h := vertexC_normSq
  rw [coe_smul_eq, div_eq_iff (denom_ne_zero A vertexC)]
  change _ = _ * (((A 1 0 : ℝ) : ℂ) * _ + ((A 1 1 : ℝ) : ℂ))
  apply Complex.ext
  · simp [A]
    linear_combination -h
  · simp [A]
    ring

/-- The real part of the image of `vertexC` under `A`. -/
theorem A_smul_vertexC_re : (A • vertexC).re = -vertexC.re :=
  (congrArg Complex.re coe_A_smul_vertexC :)

/-- The imaginary part of the image of `vertexC` under `A`. -/
theorem A_smul_vertexC_im : (A • vertexC).im = vertexC.im :=
  (congrArg Complex.im coe_A_smul_vertexC :)

/-- The distance between the vertices of order two and seven. -/
theorem cosh_dist_vertexA : Real.cosh (dist vertexA vertexC) = 1 / vertexC.im := by
  have hy := vertexC.im_ne_zero
  rw [cosh_dist', I_re, I_im]
  field_simp
  linear_combination vertexC_normSq

/-- The hyperbolic cosine of the distance between `vertexC` and its image under `A`. -/
theorem cosh_dist_vertexC_A :
    Real.cosh (dist vertexC (A • vertexC)) = (lam ^ 2 - 2) / (4 - lam ^ 2) := by
  rw [cosh_dist', A_smul_vertexC_re, A_smul_vertexC_im]
  have h : (4 - lam ^ 2) ≠ 0 := by linarith [lam_sq_lt]
  rw [div_eq_div_iff (by positivity) h]
  linear_combination (4 - lam ^ 2) * (4 * vertexC_re_sq + 2 * vertexC_im_sq) -
    2 * (lam ^ 2 - 2) * vertexC_im_sq

end TriangleGroup237
