/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Complex.Angle
public import TriangleGroup237.DirichletCell

/-!
# The geodesic triangle with angles `π / 2`, `π / 3`, `π / 7`

We define the angle at `o` between the geodesics to `z` and `w` through polar coordinates. For `z`
and `w` different from `o` it is characterized by the hyperbolic law of cosines
`cosh_dist_eq_angle`, and it is invariant under `SL(2, ℝ)`. The definition is not compared with the
angle between tangent vectors. The points `vertexA`, `vertexB`, `vertexC` are distinct, and the
triangle that they span has the angles `π / 2`, `π / 3` and `π / 7`. We also show that `vertexB` is
a point of the Dirichlet cell at `vertexC` where the bound for the circumradius is attained.
-/

@[expose] public section

noncomputable section

namespace TriangleGroup237

open UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

/-! ### Angles -/

/-- The angle at `o` between the geodesics from `o` to `z` and from `o` to `w`, defined through
polar coordinates and characterized by the law of cosines `cosh_dist_eq_angle`. If `z = o` or
`w = o`, the value is `π / 2` by convention. -/
def hyperbolicAngle (o z w : ℍ) : ℝ := InnerProductGeometry.angle (polar o z) (polar o w)

/-- The hyperbolic law of cosines. -/
theorem cosh_dist_eq_angle (o z w : ℍ) : Real.cosh (dist z w) =
    Real.cosh (dist o z) * Real.cosh (dist o w) -
      Real.sinh (dist o z) * Real.sinh (dist o w) * Real.cos (hyperbolicAngle o z w) := by
  have h := InnerProductGeometry.cos_angle_mul_norm_mul_norm (polar o z) (polar o w)
  rw [norm_polar, norm_polar, Complex.inner] at h
  rw [cosh_dist_eq_sub_polar o z w, hyperbolicAngle, mul_comm (_ * _) (Real.cos _), h,
    ← Complex.conj_re]
  simp [mul_comm]

private theorem cos_hyperbolicAngle_eq {o z w : ℍ} (hz : z ≠ o) (hw : w ≠ o) {c : ℝ} :
    Real.cos (hyperbolicAngle o z w) = c ↔ Real.cosh (dist z w) =
      Real.cosh (dist o z) * Real.cosh (dist o w) -
        Real.sinh (dist o z) * Real.sinh (dist o w) * c := by
  have hpos : 0 < Real.sinh (dist o z) * Real.sinh (dist o w) :=
    mul_pos (Real.sinh_pos_iff.mpr (dist_pos.mpr hz.symm))
      (Real.sinh_pos_iff.mpr (dist_pos.mpr hw.symm))
  rw [cosh_dist_eq_angle o z w, sub_right_inj, mul_right_inj' hpos.ne']

/-- The angle at `o` is zero if and only if one of the two other points lies on the geodesic segment
from `o` to the other one. -/
theorem hyperbolicAngle_eq_zero_iff {o z w : ℍ} (hz : z ≠ o) (hw : w ≠ o) :
    hyperbolicAngle o z w = 0 ↔
      dist o z + dist z w = dist o w ∨ dist o w + dist w z = dist o z := by
  have h0 : hyperbolicAngle o z w = 0 ↔ Real.cos (hyperbolicAngle o z w) = 1 := by
    rw [← Real.cos_zero]
    exact (Real.injOn_cos.eq_iff ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ ⟨le_rfl, Real.pi_pos.le⟩).symm
  rw [h0, cos_hyperbolicAngle_eq hz hw, mul_one, ← Real.cosh_sub, ← Real.cosh_abs (_ - _),
    Real.cosh_strictMonoOn.injOn.eq_iff dist_nonneg (abs_nonneg _), dist_comm w z]
  rcases abs_cases (dist o z - dist o w) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;>
    constructor <;> intro h₁
  · right; linarith
  · rcases h₁ with h₁ | h₁ <;> linarith [dist_nonneg (x := z) (y := w)]
  · left; linarith
  · rcases h₁ with h₁ | h₁ <;> linarith [dist_nonneg (x := z) (y := w)]

/-- The angle at `o` is `π` if and only if `o` lies on the geodesic segment between the two other
points. -/
theorem hyperbolicAngle_eq_pi_iff {o z w : ℍ} (hz : z ≠ o) (hw : w ≠ o) :
    hyperbolicAngle o z w = Real.pi ↔ dist z o + dist o w = dist z w := by
  have h0 : hyperbolicAngle o z w = Real.pi ↔ Real.cos (hyperbolicAngle o z w) = -1 := by
    rw [← Real.cos_pi]
    exact (Real.injOn_cos.eq_iff ⟨InnerProductGeometry.angle_nonneg _ _,
      InnerProductGeometry.angle_le_pi _ _⟩ ⟨Real.pi_pos.le, le_rfl⟩).symm
  rw [h0, cos_hyperbolicAngle_eq hz hw, mul_neg_one, sub_neg_eq_add, ← Real.cosh_add,
    Real.cosh_strictMonoOn.injOn.eq_iff dist_nonneg (add_nonneg dist_nonneg dist_nonneg),
    dist_comm z o, eq_comm]

/-- The angle is invariant under the action of `SL(2, ℝ)`. -/
theorem hyperbolicAngle_smul (g : SL(2, ℝ)) (o z w : ℍ) :
    hyperbolicAngle (g • o) (g • z) (g • w) = hyperbolicAngle o z w := by
  have hd := denom_ne_zero g o
  rw [hyperbolicAngle, polar_smul, polar_smul,
    Complex.angle_mul_right (div_ne_zero ((map_ne_zero _).mpr hd) hd), hyperbolicAngle]

private theorem polar_ne_zero {o z : ℍ} (h : z ≠ o) : polar o z ≠ 0 := by
  rw [← norm_pos_iff, norm_polar, Real.sinh_pos_iff, dist_pos]
  exact h.symm

private theorem angle_eq_of_eq_mul {p q : ℂ} {r φ : ℝ} (hr : 0 < r) (hφ : φ ∈ Set.Icc 0 Real.pi)
    (hq : q ≠ 0) (h : p = r * (Real.cos φ + Real.sin φ * Complex.I) * q) :
    InnerProductGeometry.angle p q = φ := by
  have hdiv : p / q = r * (Complex.cos φ + Complex.sin φ * Complex.I) := by
    rw [h, mul_div_cancel_right₀ _ hq, Complex.ofReal_cos, Complex.ofReal_sin]
  have harg : (p / q).arg = φ := by
    rw [hdiv]
    exact Complex.arg_mul_cos_add_sin_mul_I hr ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩
  have hp : p ≠ 0 := by
    rintro rfl
    rw [zero_div, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero] at hdiv
    rcases hdiv with h' | h'
    · exact hr.ne' h'
    · rw [← Complex.exp_mul_I] at h'
      exact Complex.exp_ne_zero _ h'
  rw [Complex.angle_eq_abs_arg hp hq, harg, abs_of_nonneg hφ.1]

private theorem vertexB_re : vertexB.re = 0 := rfl

/-- The vertices of order three and seven are different. -/
theorem vertexB_ne_vertexC : vertexB ≠ vertexC := fun h => by
  have h1 := congrArg UpperHalfPlane.re h
  rw [vertexB_re] at h1
  exact vertexC_re_pos.ne h1

/-- The vertices of order two and seven are different. -/
theorem vertexA_ne_vertexC : vertexA ≠ vertexC := fun h => by
  have h1 := congrArg UpperHalfPlane.re h
  rw [I_re] at h1
  exact vertexC_re_pos.ne h1

/-- The vertices of order two and three are different. -/
theorem vertexA_ne_vertexB : vertexA ≠ vertexB := fun h => by
  have h1 := rootMinus_mul_vertexB_im_sq
  rw [← h, I_im, one_pow, mul_one] at h1
  exact rootMinus_lt_rootPlus.ne h1

private theorem polar_vertexC_vertexA : polar vertexC vertexA =
    (√3 / 2 : ℝ) * (Real.cos (Real.pi / 7) + Real.sin (Real.pi / 7) * Complex.I) *
      polar vertexC vertexB := by
  have hcos : Real.cos (Real.pi / 7) = lam / 2 := by rw [lam, mul_div_cancel_left₀ _ two_ne_zero]
  have hsin : Real.sin (Real.pi / 7) = vertexC.im / 2 := by
    rw [vertexC_im, mul_div_cancel_left₀ _ two_ne_zero]
  have hx : vertexC.re = rootPlus - rootMinus := rootPlus_sub_rootMinus.symm
  have hl := rootPlus_add_rootMinus
  have hxy := vertexC_normSq
  have hm := rootPlus_mul_rootMinus
  have hh := rootMinus_mul_vertexB_im
  have hh2 := rootMinus_mul_vertexB_im_sq
  have hy := vertexC.im_ne_zero
  have hh0 := vertexB.im_ne_zero
  rw [hcos, hsin]
  apply Complex.ext
  · rw [Complex.mul_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul, polar_re, polar_re, polar_im,
      vertexB_re, I_re, I_im, ← hh]
    simp
    field_simp
    grind
  · rw [Complex.mul_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, polar_re, polar_im, polar_im,
      vertexB_re, I_re, I_im, ← hh]
    simp
    field_simp
    grind

private theorem polar_vertexB_vertexC : polar vertexB vertexC =
    (2 / vertexC.im : ℝ) * (Real.cos (Real.pi / 3) + Real.sin (Real.pi / 3) * Complex.I) *
      polar vertexB vertexA := by
  have hx : vertexC.re = rootPlus - rootMinus := rootPlus_sub_rootMinus.symm
  have hxy := vertexC_normSq
  have hm := rootPlus_mul_rootMinus
  have hh := rootMinus_mul_vertexB_im
  have hh2 := rootMinus_mul_vertexB_im_sq
  have hy := vertexC.im_ne_zero
  have hh0 := vertexB.im_ne_zero
  rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
  apply Complex.ext
  · rw [Complex.mul_re, Complex.re_ofReal_mul, Complex.im_ofReal_mul, polar_re, polar_re, polar_im,
      vertexB_re, I_re, I_im, ← hh]
    simp
    field_simp
    grind
  · rw [Complex.mul_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, polar_re, polar_im, polar_im,
      vertexB_re, I_re, I_im, ← hh]
    simp
    field_simp
    grind

/-- The angle at the vertex of order two is `π / 2`. -/
theorem angle_vertexA : hyperbolicAngle vertexA vertexB vertexC = Real.pi / 2 := by
  rw [hyperbolicAngle, ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two, Complex.inner,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  have hre : (polar vertexA vertexC).re = 0 := by
    rw [polar_re, I_re, I_im, sub_zero, vertexC_normSq]
    simp
  have him : (polar vertexA vertexB).im = 0 := by
    rw [polar_im, I_re, vertexB_re, sub_zero, zero_div]
  rw [hre, him]
  simp

/-- The angle at the vertex of order three is `π / 3`. -/
theorem angle_vertexB : hyperbolicAngle vertexB vertexA vertexC = Real.pi / 3 := by
  have hπ := Real.pi_pos
  rw [hyperbolicAngle, InnerProductGeometry.angle_comm]
  exact angle_eq_of_eq_mul (div_pos two_pos vertexC.im_pos) ⟨by positivity, by linarith⟩
    (polar_ne_zero vertexA_ne_vertexB) polar_vertexB_vertexC

/-- The angle at the vertex of order seven is `π / 7`. -/
theorem angle_vertexC : hyperbolicAngle vertexC vertexA vertexB = Real.pi / 7 := by
  have hπ := Real.pi_pos
  exact angle_eq_of_eq_mul (by positivity) ⟨by positivity, by linarith⟩
    (polar_ne_zero vertexB_ne_vertexC) polar_vertexC_vertexA

/-! ### The circumradius of the cell -/

/-- The distance between the vertices of order three and seven: the bound `cosh_dist_sq_le` holds
with equality. -/
theorem cosh_dist_vertexB :
    3 * (4 - lam ^ 2) * Real.cosh (dist vertexB vertexC) ^ 2 = lam ^ 2 := by
  have hl := rootPlus_add_rootMinus
  have hxy := vertexC_normSq
  have hy2 := vertexC_im_sq
  have hh := rootMinus_mul_vertexB_im
  have hh2 := rootMinus_mul_vertexB_im_sq
  have hy := vertexC.im_ne_zero
  have hh0 := vertexB.im_ne_zero
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [cosh_dist', vertexB_re, ← hy2]
  field_simp
  grind

private theorem polar_neighbor_zero :
    polar vertexC (A • vertexC) = (2 / vertexC.im : ℝ) * polar vertexC vertexA := by
  have hxy := vertexC_normSq
  have hy := vertexC.im_ne_zero
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, polar_re, polar_re, A_smul_vertexC_re, A_smul_vertexC_im, I_re,
      I_im]
    field_simp
    grind
  · rw [Complex.im_ofReal_mul, polar_im, polar_im, A_smul_vertexC_re, A_smul_vertexC_im, I_re,
      I_im]
    field_simp
    ring

/-- The product of the polar coordinates of `vertexB` and of a neighbour points in the direction
of the angle `(2 * k + 1) * π / 7`. -/
private theorem exists_polar_mul_conj : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℤ,
    (polar vertexC vertexB * conj (polar vertexC (neighbor k))).re =
      M * Real.cos ((2 * k + 1) * (Real.pi / 7)) := by
  refine ⟨2 / vertexC.im * (√3 / 2) * ‖polar vertexC vertexB‖ ^ 2,
    mul_nonneg (mul_nonneg (div_nonneg two_pos.le vertexC.im_pos.le) (by positivity))
      (by positivity), fun k => ?_⟩
  have hmul : polar vertexC vertexB * conj (polar vertexC (neighbor k)) =
      (2 / vertexC.im * (√3 / 2) * ‖polar vertexC vertexB‖ ^ 2 : ℝ) *
        Complex.exp ((-((2 * k + 1) * (Real.pi / 7)) : ℝ) * Complex.I) := by
    rw [neighbor, polar_AB_zpow_smul, polar_neighbor_zero, polar_vertexC_vertexA,
      Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]
    have hsplit : Complex.exp ((-((2 * k + 1) * (Real.pi / 7)) : ℝ) * Complex.I) =
        conj (Complex.exp ((Real.pi / 7 : ℝ) * Complex.I)) *
          conj (Complex.exp (k * (2 * (Real.pi / 7) : ℝ) * Complex.I)) := by
      rw [← Complex.exp_conj, ← Complex.exp_conj, ← Complex.exp_add]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      congr 1
      push_cast
      ring
    have hnorm : ((2 / vertexC.im * (√3 / 2) * ‖polar vertexC vertexB‖ ^ 2 : ℝ) : ℂ) =
        (2 / vertexC.im : ℝ) * (√3 / 2 : ℝ) *
          (polar vertexC vertexB * conj (polar vertexC vertexB)) := by
      rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [hsplit, hnorm]
    simp only [map_mul, Complex.conj_ofReal]
    ring
  rw [hmul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private theorem cos_odd_mul_le (k : Fin 7) :
    Real.cos ((2 * (k : ℤ) + 1) * (Real.pi / 7)) ≤ Real.cos (Real.pi / 7) := by
  have hπ := Real.pi_pos
  have hk : ((k : ℤ) : ℝ) ≤ 6 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hk0 : (0 : ℝ) ≤ ((k : ℤ) : ℝ) := by positivity
  have h₁ : 0 ≤ Real.sin ((((k : ℤ) : ℝ) + 1) * (Real.pi / 7)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have h₂ : 0 ≤ Real.sin (((k : ℤ) : ℝ) * (Real.pi / 7)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have h := Real.cos_sub_cos ((2 * ((k : ℤ) : ℝ) + 1) * (Real.pi / 7)) (Real.pi / 7)
  rw [show ((2 * ((k : ℤ) : ℝ) + 1) * (Real.pi / 7) + Real.pi / 7) / 2 =
      (((k : ℤ) : ℝ) + 1) * (Real.pi / 7) by ring,
    show ((2 * ((k : ℤ) : ℝ) + 1) * (Real.pi / 7) - Real.pi / 7) / 2 =
      ((k : ℤ) : ℝ) * (Real.pi / 7) by ring] at h
  nlinarith [mul_nonneg h₁ h₂]

/-- The generators `A` and `B` map `vertexC` to the same point. -/
theorem B_smul_vertexC : B • vertexC = A • vertexC := by
  have h : A • B • vertexC = vertexC := by rw [← mul_smul, AB_smul_vertexC]
  have h' : A • A • B • vertexC = B • vertexC := by
    rw [← mul_smul, ← pow_two, A_sq, SL_neg_one_smul]
  rw [← h', h]

/-- The point `vertexB` belongs to the Dirichlet cell at `vertexC`. Together with
`cosh_dist_vertexB` this shows that the bound for the circumradius is sharp. -/
theorem vertexB_mem_dirichletCell : vertexB ∈ dirichletCell triangleGroup vertexC := by
  rw [dirichletCell_eq_heptagon]
  refine Set.mem_iInter.mpr fun k => ?_
  change dist vertexB vertexC ≤ dist vertexB (neighbor k)
  obtain ⟨M, hM, hpolar⟩ := exists_polar_mul_conj
  have h0 : dist vertexB (neighbor 0) = dist vertexB vertexC := by
    have h := dist_smul B vertexB vertexC
    rw [B_smul_vertexB, B_smul_vertexC] at h
    rwa [neighbor, zpow_zero, one_smul]
  have e0 := cosh_dist_eq_sub_polar vertexC vertexB (neighbor 0)
  have ek := cosh_dist_eq_sub_polar vertexC vertexB (neighbor k)
  rw [hpolar, dist_neighbor, Int.cast_zero, mul_zero, zero_add, one_mul, h0] at e0
  rw [hpolar, dist_neighbor] at ek
  rw [← Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg, e0, ek]
  linarith [mul_le_mul_of_nonneg_left (cos_odd_mul_le k) hM]

end TriangleGroup237
