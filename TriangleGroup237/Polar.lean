/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Polar coordinates and rotations in the upper half-plane

For `o z : ℍ` the complex number `polar o z` has modulus `sinh (dist o z)`, and its argument is the
direction from `o` to `z`, up to a fixed rotation. This is justified by the hyperbolic law of
cosines `cosh_dist_eq_sub_polar`, and the coordinate is conformal at `o` by `hasDerivAt_polar`. An
element of `SL(2, ℝ)` fixing `o` acts on the coordinate by multiplication with `(denom g o)⁻¹ ^ 2`,
a complex number of modulus one.

The results of this file hold for arbitrary elements of `SL(2, ℝ)`.
-/

@[expose] public section

noncomputable section

namespace TriangleGroup237

open Matrix UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

/-! ### The polar coordinate -/

/-- The polar coordinate of `z` at `o`, a complex number of modulus `sinh (dist o z)` whose
argument records the direction from `o` to `z`. -/
def polar (o z : ℍ) : ℂ := ((z : ℂ) - o) * (conj (z : ℂ) - o) / (2 * z.im * o.im)

/-- The real part of the polar coordinate. -/
theorem polar_re (o z : ℍ) : (polar o z).re =
    ((z.re - o.re) ^ 2 + z.im ^ 2 - o.im ^ 2) / (2 * z.im * o.im) := by
  have h : (2 * z.im * o.im : ℂ) = ((2 * z.im * o.im : ℝ) : ℂ) := by push_cast; rfl
  rw [polar, h, Complex.div_ofReal_re]
  simp [Complex.mul_re]
  ring

/-- The imaginary part of the polar coordinate. -/
theorem polar_im (o z : ℍ) : (polar o z).im = (o.re - z.re) / z.im := by
  have h : (2 * z.im * o.im : ℂ) = ((2 * z.im * o.im : ℝ) : ℂ) := by push_cast; rfl
  have ho := o.im_ne_zero
  have hz := z.im_ne_zero
  rw [polar, h, Complex.div_ofReal_im]
  simp [Complex.mul_im]
  field_simp
  ring

/-- The hyperbolic law of cosines in polar coordinates at `o`. -/
theorem cosh_dist_eq_sub_polar (o z w : ℍ) : Real.cosh (dist z w) =
    Real.cosh (dist o z) * Real.cosh (dist o w) - (polar o z * conj (polar o w)).re := by
  have ho := o.im_ne_zero
  have hz := z.im_ne_zero
  have hw := w.im_ne_zero
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, polar_re, polar_re, polar_im, polar_im,
    cosh_dist', cosh_dist', cosh_dist']
  field_simp
  ring

/-- The squared modulus of the polar coordinate. -/
theorem norm_polar_sq (o z : ℍ) : ‖polar o z‖ ^ 2 = Real.cosh (dist o z) ^ 2 - 1 := by
  have h := cosh_dist_eq_sub_polar o z z
  rw [dist_self, Real.cosh_zero, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq] at h
  linarith

/-- The modulus of the polar coordinate is the hyperbolic sine of the distance. -/
theorem norm_polar (o z : ℍ) : ‖polar o z‖ = Real.sinh (dist o z) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sinh_nonneg_iff.mpr dist_nonneg), norm_polar_sq,
    Real.sinh_sq]

/-- The polar coordinate at `o` is conformal at `o`, with complex derivative `-i / Im o`. So it
multiplies all tangent directions at `o` by the same complex number. -/
theorem hasDerivAt_polar (o : ℍ) :
    HasDerivAt (fun z : ℂ => polar o (ofComplex z)) (-Complex.I / o.im) o := by
  have ho : (o.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.im_ne_zero
  have hcont : ContinuousAt (fun z : ℂ => (conj z - o) / (2 * z.im * o.im)) o := by
    refine ContinuousAt.div₀ (by fun_prop) (by fun_prop) ?_
    rw [coe_im]
    exact mul_ne_zero (mul_ne_zero two_ne_zero ho) ho
  have hval : (conj (o : ℂ) - o) / (2 * (o : ℂ).im * o.im) = -Complex.I / o.im := by
    rw [← neg_sub, Complex.sub_conj, coe_im]
    push_cast
    field_simp
  rw [hasDerivAt_iff_tendsto_slope, ← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (isOpen_upperHalfPlaneSet.mem_nhds o.im_pos)] with z hz him
  have hself : polar o (ofComplex o) = 0 := by simp [polar]
  rw [slope_def_field, hself, sub_zero, polar, ofComplex_apply_of_im_pos him]
  have hne := sub_ne_zero.mpr hz
  field_simp
  rfl

/-! ### The action of `SL(2, ℝ)` -/

/-- The action of `SL(2, ℝ)` in terms of the entries of a matrix. -/
theorem coe_smul_eq (g : SL(2, ℝ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = (g 0 0 * z + g 0 1) / denom g z := coe_specialLinearGroup_apply g z

/-- The imaginary part of a translate. -/
theorem im_smul_eq (g : SL(2, ℝ)) (z : ℍ) : (g • z).im = z.im / Complex.normSq (denom g z) := by
  have h := moebius_im (g : GL (Fin 2) ℝ) z
  rw [← coe_im, coe_smul_eq]
  simpa [num] using h

private theorem ofReal_im_smul (g : SL(2, ℝ)) (z : ℍ) :
    ((g • z).im : ℂ) = z.im / (denom g z * conj (denom g z)) := by
  rw [im_smul_eq, Complex.mul_conj, Complex.ofReal_div]

/-- The central element `-1` of `SL(2, ℝ)` acts trivially. -/
theorem SL_neg_one_smul (z : ℍ) : (-1 : SL(2, ℝ)) • z = z := by
  ext1
  rw [coe_smul_eq, div_eq_iff (denom_ne_zero (-1 : SL(2, ℝ)) z)]
  change _ = _ * ((((-1 : SL(2, ℝ)) 1 0 : ℝ) : ℂ) * _ + (((-1 : SL(2, ℝ)) 1 1 : ℝ) : ℂ))
  simp

/-- Transport of the polar coordinate by an element of `SL(2, ℝ)`. -/
theorem polar_smul (g : SL(2, ℝ)) (o z : ℍ) :
    polar (g • o) (g • z) = polar o z * (conj (denom g o) / denom g o) := by
  have hdet : (g 0 0 * g 1 1 - g 0 1 * g 1 0 : ℂ) = 1 := by
    have h := g.det_coe
    rw [det_fin_two] at h
    exact_mod_cast h
  have hd := denom_ne_zero g o
  have he := denom_ne_zero g z
  have hd' : conj (denom g o) ≠ 0 := (map_ne_zero _).mpr hd
  have he' : conj (denom g z) ≠ 0 := (map_ne_zero _).mpr he
  have ho : (o.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr o.im_ne_zero
  have hz : (z.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr z.im_ne_zero
  have h₁ : ((g • z : ℍ) : ℂ) - (g • o : ℍ) = (z - o) / (denom g z * denom g o) := by
    rw [coe_smul_eq, coe_smul_eq, div_sub_div _ _ he hd]
    congr 1
    change _ * (g 1 0 * (o : ℂ) + g 1 1) - (g 1 0 * (z : ℂ) + g 1 1) * _ = _
    linear_combination (z - o : ℂ) * hdet
  have h₂ : conj ((g • z : ℍ) : ℂ) - (g • o : ℍ) =
      (conj (z : ℂ) - o) / (conj (denom g z) * denom g o) := by
    rw [coe_smul_eq, coe_smul_eq, map_div₀, div_sub_div _ _ he' hd]
    congr 1
    have hc : conj (denom g z) = g 1 0 * conj (z : ℂ) + g 1 1 := by
      change conj (g 1 0 * (z : ℂ) + g 1 1) = _
      simp
    rw [hc]
    change _ * (g 1 0 * (o : ℂ) + g 1 1) - _ = _
    simp only [map_add, map_mul, Complex.conj_ofReal]
    linear_combination (conj (z : ℂ) - o : ℂ) * hdet
  rw [polar, polar, h₁, h₂, ofReal_im_smul, ofReal_im_smul]
  field_simp

/-! ### Elements fixing a point -/

/-- The factor `denom g z` has squared modulus one when `g` fixes `z`. -/
theorem normSq_denom_of_fixed {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) :
    Complex.normSq (denom g z) = 1 := by
  have h := im_smul_eq g z
  have hpos := normSq_denom_pos (g : GL (Fin 2) ℝ) z.im_ne_zero
  rw [hg, eq_div_iff hpos.ne'] at h
  exact mul_left_cancel₀ z.im_ne_zero (h.trans (mul_one _).symm)

/-- The factor `denom g z` has modulus one when `g` fixes `z`. -/
theorem norm_denom_of_fixed {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) : ‖denom g z‖ = 1 := by
  have h := normSq_denom_of_fixed hg
  rwa [Complex.normSq_eq_norm_sq, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero] at h

/-- The matrix entries of an element fixing `z`, in terms of `denom g z`. -/
theorem entries_of_fixed {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) :
    g 1 0 = (denom g z).im / z.im ∧ g 1 1 = (denom g z).re - z.re * g 1 0 ∧
      g 0 0 = (denom g z).re + z.re * g 1 0 ∧ g 0 1 = -(z.re ^ 2 + z.im ^ 2) * g 1 0 := by
  have hz := z.im_ne_zero
  have hre : (denom g z).re = g 1 0 * z.re + g 1 1 := by
    change (g 1 0 * (z : ℂ) + g 1 1).re = _
    simp
  have him : (denom g z).im = g 1 0 * z.im := by
    change (g 1 0 * (z : ℂ) + g 1 1).im = _
    simp
  have h := congrArg UpperHalfPlane.coe hg
  rw [coe_smul_eq, div_eq_iff (denom_ne_zero g z)] at h
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  rw [Complex.mul_re, hre, him] at h₁
  rw [Complex.mul_im, hre, him] at h₂
  simp at h₁ h₂
  have h₃ : g 0 0 = 2 * (g 1 0 * z.re) + g 1 1 := by
    apply mul_right_cancel₀ hz
    linear_combination h₂
  refine ⟨by rw [him, mul_div_cancel_right₀ _ hz], by rw [hre]; ring, by rw [hre, h₃]; ring, ?_⟩
  linear_combination h₁ - z.re * h₃

/-- The trace of an element fixing `z`. -/
theorem trace_of_fixed {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) :
    g.val.trace = 2 * (denom g z).re := by
  obtain ⟨-, h₁₁, h₀₀, -⟩ := entries_of_fixed hg
  rw [trace_fin_two, h₀₀, h₁₁]
  ring

/-- The cocycle relation for `denom` on `SL(2, ℝ)`. -/
theorem denom_mul (g h : SL(2, ℝ)) (z : ℍ) :
    denom (g * h : SL(2, ℝ)) z = denom g (h • z : ℍ) * denom h z := by
  have key := denom_cocycle (g : GL (Fin 2) ℝ) (h : GL (Fin 2) ℝ) z.im_ne_zero
  rw [show num (h : GL (Fin 2) ℝ) z / denom (h : GL (Fin 2) ℝ) z = ((h • z : ℍ) : ℂ) from
    (coe_smul_eq h z).symm] at key
  rw [← key, map_mul]

/-- The trace of an element with a fixed point has absolute value at most two. -/
theorem abs_trace_le_two_of_fixed {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) :
    |g.val.trace| ≤ 2 := by
  have h := Complex.abs_re_le_norm (denom g z)
  rw [norm_denom_of_fixed hg] at h
  rw [trace_of_fixed hg, abs_mul, abs_two]
  linarith

/-- The homomorphism `g ↦ denom g z` from the stabilizer of `z` to the complex numbers. Its values
have modulus one. -/
def denomHom (z : ℍ) : MulAction.stabilizer SL(2, ℝ) z →* ℂ where
  toFun g := denom g.val z
  map_one' := by simp
  map_mul' g h := by
    have hh : h.val • z = z := h.prop
    rw [Subgroup.coe_mul, denom_mul, hh]

/-- An element of `SL(2, ℝ)` fixing `z` is determined by `denom g z`. -/
theorem denomHom_injective (z : ℍ) : Function.Injective (denomHom z) := by
  intro g h hgh
  have hgh' : denom g.val z = denom h.val z := hgh
  obtain ⟨g₁₀, g₁₁, g₀₀, g₀₁⟩ := entries_of_fixed (show g.val • z = z from g.prop)
  obtain ⟨h₁₀, h₁₁, h₀₀, h₀₁⟩ := entries_of_fixed (show h.val • z = z from h.prop)
  have e₁₀ : g.val 1 0 = h.val 1 0 := by rw [g₁₀, h₁₀, hgh']
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact (g₀₀.trans (by rw [hgh', e₁₀])).trans h₀₀.symm
  · exact (g₀₁.trans (by rw [e₁₀])).trans h₀₁.symm
  · exact e₁₀
  · exact (g₁₁.trans (by rw [hgh', e₁₀])).trans h₁₁.symm

/-- The inverse of an element fixing `z` has the complex conjugate factor. -/
theorem denom_inv_of_fixed {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) :
    denom (g⁻¹ : SL(2, ℝ)) z = conj (denom g z) := by
  have h := denom_mul g⁻¹ g z
  rw [inv_mul_cancel, hg, map_one, denom_one] at h
  apply mul_right_cancel₀ (denom_ne_zero g z)
  rw [← h, mul_comm, Complex.mul_conj, normSq_denom_of_fixed hg, Complex.ofReal_one]

/-- An element fixing `o` multiplies the polar coordinate at `o` by a complex number of modulus
one. -/
theorem polar_smul_of_fixed {g : SL(2, ℝ)} {o : ℍ} (hg : g • o = o) (z : ℍ) :
    polar o (g • z) = polar o z * conj (denom g o) ^ 2 := by
  have h := polar_smul g o z
  have h1 : conj (denom g o) * denom g o = 1 := by
    rw [mul_comm, Complex.mul_conj, normSq_denom_of_fixed hg, Complex.ofReal_one]
  rw [hg, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_left h1, ← pow_two] at h
  exact h

/-- The powers of an element fixing `z` fix `z`. -/
theorem zpow_smul_of_fixed {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) (k : ℤ) : g ^ k • z = z :=
  zpow_mem (K := MulAction.stabilizer SL(2, ℝ) z) hg k

/-- The rotation factor of a power. -/
theorem denom_zpow_of_fixed {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) (k : ℤ) :
    denom (g ^ k : SL(2, ℝ)) z = denom g z ^ k :=
  map_zpow (denomHom z) ⟨g, hg⟩ k

/-- The trace of a product of two elements with fixed points `o` and `w`. -/
theorem trace_mul_of_fixed {g h : SL(2, ℝ)} {o w : ℍ} (hg : g • o = o) (hh : h • w = w) :
    (g * h).val.trace = 2 * (denom g o).re * (denom h w).re -
      2 * (denom g o).im * (denom h w).im * Real.cosh (dist o w) := by
  obtain ⟨g₁₀, g₁₁, g₀₀, g₀₁⟩ := entries_of_fixed hg
  obtain ⟨h₁₀, h₁₁, h₀₀, h₀₁⟩ := entries_of_fixed hh
  have ho := o.im_ne_zero
  have hw := w.im_ne_zero
  rw [SpecialLinearGroup.coe_mul, trace_fin_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_two, g₀₀, g₀₁, g₁₁, h₀₀, h₀₁, h₁₁, g₁₀, h₁₀, cosh_dist']
  field_simp
  ring

/-- The trace of the commutator of an element fixing `o` with an arbitrary element `g` measures the
distance between `o` and `g • o`. -/
theorem trace_commutator_of_fixed {h : SL(2, ℝ)} {o : ℍ} (hh : h • o = o) (g : SL(2, ℝ)) :
    (h * g * h⁻¹ * g⁻¹).val.trace = 2 * (denom h o).re ^ 2 +
      2 * (denom h o).im ^ 2 * Real.cosh (dist o (g • o)) := by
  have hi : h⁻¹ • o = o := by rw [inv_smul_eq_iff, hh]
  have hk : (g * h⁻¹ * g⁻¹) • g • o = g • o := by
    rw [mul_smul, mul_smul, inv_smul_smul, hi]
  have hd : denom (g * h⁻¹ * g⁻¹ : SL(2, ℝ)) (g • o : ℍ) = conj (denom h o) := by
    have h₁ := denom_mul g⁻¹ g o
    rw [inv_mul_cancel, map_one, denom_one] at h₁
    rw [denom_mul, inv_smul_smul, denom_mul, hi, denom_inv_of_fixed hh]
    linear_combination -conj (denom h o) * h₁
  rw [mul_assoc, mul_assoc, ← mul_assoc g, trace_mul_of_fixed hh hk, hd, Complex.conj_re,
    Complex.conj_im]
  ring

/-! ### Rounding an angle -/

/-- Rotating a complex number by a suitable multiple of `φ` brings its argument to within `φ / 2`
of zero. -/
theorem exists_rotation_near {φ : ℝ} (hφ : 0 < φ) (c : ℂ) : ∃ k : ℤ, ∃ d : ℝ, |d| ≤ φ / 2 ∧
    c * Complex.exp (k * φ * Complex.I) = ‖c‖ * Complex.exp (d * Complex.I) := by
  refine ⟨-round (c.arg / φ), c.arg - round (c.arg / φ) * φ, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (abs_sub_round (c.arg / φ)) hφ.le
    rw [← abs_of_pos hφ, ← abs_mul, abs_of_pos hφ, sub_mul, div_mul_cancel₀ _ hφ.ne'] at h
    linarith
  · nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I c]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- If `h` rotates about `z` with factor `exp (-φ i)`, then every element fixing `z` agrees, up to
a power of `h`, with a rotation whose factor `exp (d i)` satisfies `|d| ≤ φ / 2`. -/
theorem exists_mul_zpow_near {g h : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) (hh : h • z = z) {φ : ℝ}
    (hφ : 0 < φ) (hd : denom h z = Complex.exp ((-φ : ℝ) * Complex.I)) :
    ∃ k : ℤ, ∃ d : ℝ, |d| ≤ φ / 2 ∧
      denom (g * h ^ k : SL(2, ℝ)) z = Complex.exp (d * Complex.I) := by
  obtain ⟨k, d, hdφ, hk⟩ := exists_rotation_near hφ (denom g z)
  refine ⟨-k, d, hdφ, ?_⟩
  rw [norm_denom_of_fixed hg, Complex.ofReal_one, one_mul] at hk
  rw [denom_mul, zpow_smul_of_fixed hh, denom_zpow_of_fixed hh, hd, ← Complex.exp_int_mul, ← hk]
  congr 2
  push_cast
  ring

/-- An element fixing `z` with rotation factor one is the identity. -/
theorem eq_one_of_denom_eq_one {g : SL(2, ℝ)} {z : ℍ} (hg : g • z = z) (hd : denom g z = 1) :
    g = 1 := by
  have h : denomHom z ⟨g, hg⟩ = denomHom z 1 := by
    rw [map_one]
    exact hd
  exact congrArg Subtype.val (denomHom_injective z h)

end TriangleGroup237
