/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import TriangleGroup237.DirichletCell

/-!
# The Dirichlet cell in the Klein model

The Klein coordinate `klein o z` is a complex number of modulus `tanh (dist o z)`. The map
`klein o` is a bijection from the upper half-plane onto the open unit disk. For distinct `u` and `w`,
`dist_le_dist_iff_klein` describes the points at least as close to `u` as to `w` by a linear
inequality in the disk. The perpendicular bisector is a straight chord. In this coordinate the
Dirichlet cell of the triangle group at `vertexC` is a regular Euclidean heptagon with inradius
 `√(4 cos (π / 7) ^ 2 - 3)`.
-/

@[expose] public section

noncomputable section

namespace TriangleGroup237

open UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

/-! ### The Klein coordinate -/

/-- The Klein coordinate of `z` at `o`. -/
def klein (o z : ℍ) : ℂ := polar o z / Real.cosh (dist o z)

/-- The modulus of the Klein coordinate is the hyperbolic tangent of the distance. -/
theorem norm_klein (o z : ℍ) : ‖klein o z‖ = Real.tanh (dist o z) := by
  rw [klein, norm_div, norm_polar, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le,
    Real.tanh_eq_sinh_div_cosh]

/-- The squared modulus of the Klein coordinate. -/
theorem norm_klein_sq (o z : ℍ) : ‖klein o z‖ ^ 2 = 1 - (Real.cosh (dist o z) ^ 2)⁻¹ := by
  have h := (Real.cosh_pos (dist o z)).ne'
  rw [klein, norm_div, div_pow, norm_polar_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  field_simp

/-- The modulus of the Klein coordinate is less than one. -/
theorem norm_klein_lt_one (o z : ℍ) : ‖klein o z‖ < 1 :=
  norm_klein o z ▸ Real.tanh_lt_one _

/-- The polar coordinate in terms of the Klein coordinate. -/
theorem polar_eq_cosh_mul_klein (o z : ℍ) : polar o z = Real.cosh (dist o z) * klein o z := by
  rw [klein, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')]

/-- Comparing distances to `u` and `w` gives a linear inequality in the Klein coordinate at `o`.
For distinct points it cuts out a closed half-plane intersected with the open disk.
For `u = w` the inequality reduces to `0 ≤ 0` throughout the disk. -/
theorem dist_le_dist_iff_klein (o u w z : ℍ) : dist z u ≤ dist z w ↔
    (klein o z * conj (polar o w - polar o u)).re ≤
      Real.cosh (dist o w) - Real.cosh (dist o u) := by
  have hH := Real.cosh_pos (dist o z)
  rw [← Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg, cosh_dist_eq_sub_polar o z u,
    cosh_dist_eq_sub_polar o z w, polar_eq_cosh_mul_klein o z, mul_assoc, mul_assoc,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_sub, ← mul_sub, mul_le_mul_iff_right₀ hH,
    map_sub, mul_sub, Complex.sub_re]
  constructor <;> intro h <;> linarith

/-- The case `u = o` of `dist_le_dist_iff_klein`. -/
theorem dist_le_iff_klein (o w z : ℍ) : dist z o ≤ dist z w ↔
    (klein o z * conj (polar o w)).re ≤ Real.cosh (dist o w) - 1 := by
  have h : polar o o = 0 := by rw [← norm_eq_zero, norm_polar, dist_self, Real.sinh_zero]
  rw [dist_le_dist_iff_klein o o w z, h, sub_zero, dist_self, Real.cosh_zero]

private theorem cosh_sub_polar_re (o z : ℍ) :
    Real.cosh (dist o z) - (polar o z).re = o.im / z.im := by
  have ho := o.im_ne_zero
  have hz := z.im_ne_zero
  rw [cosh_dist', polar_re]
  field_simp
  ring

/-- The Klein coordinate is injective. -/
theorem klein_injective (o : ℍ) : Function.Injective (klein o) := by
  intro z w h
  have hcosh : Real.cosh (dist o z) = Real.cosh (dist o w) := by
    have h' := congrArg (‖·‖ ^ 2) h
    rw [← sq_eq_sq₀ (Real.cosh_pos _).le (Real.cosh_pos _).le, ← inv_inj]
    have h₁ := norm_klein_sq o z
    have h₂ := norm_klein_sq o w
    rw [h] at h₁
    linarith
  have hpolar : polar o z = polar o w := by
    rw [klein, klein, hcosh] at h
    exact (div_left_inj₀ (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')).mp h
  have him : z.im = w.im := by
    have h₁ := cosh_sub_polar_re o z
    rw [hcosh, hpolar, cosh_sub_polar_re o w] at h₁
    exact inv_injective (mul_left_cancel₀ o.im_ne_zero h₁).symm
  have hre : z.re = w.re := by
    have h₁ := congrArg Complex.im hpolar
    rw [polar_im, polar_im, him, div_left_inj₀ w.im_ne_zero] at h₁
    linarith
  exact UpperHalfPlane.ext (Complex.ext hre him)

/-- Every point of the open unit disk is a Klein coordinate. -/
theorem exists_klein_eq (o : ℍ) {w : ℂ} (hw : ‖w‖ < 1) : ∃ z : ℍ, klein o z = w := by
  have hsq : w.re ^ 2 + w.im ^ 2 < 1 := by
    have h := pow_lt_one₀ (norm_nonneg w) hw two_ne_zero
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    linarith
  have hre : 0 < 1 - w.re := by nlinarith [sq_nonneg w.im]
  obtain ⟨H, hH, hH2⟩ : ∃ H : ℝ, 0 < H ∧ H ^ 2 * (1 - w.re ^ 2 - w.im ^ 2) = 1 := by
    have hpos : 0 < 1 - w.re ^ 2 - w.im ^ 2 := by linarith
    refine ⟨(√(1 - w.re ^ 2 - w.im ^ 2))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hpos), ?_⟩
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  have ho := o.im_ne_zero
  obtain ⟨y, hy, hyo⟩ : ∃ y : ℝ, 0 < y ∧ o.im = y * (H * (1 - w.re)) :=
    ⟨o.im / (H * (1 - w.re)), div_pos o.im_pos (mul_pos hH hre),
      (div_mul_cancel₀ _ (mul_pos hH hre).ne').symm⟩
  let z : ℍ := ⟨⟨o.re - y * (H * w.im), y⟩, hy⟩
  have hzre : z.re = o.re - y * (H * w.im) := rfl
  have hzim : z.im = y := rfl
  have hcosh : Real.cosh (dist o z) = H := by
    rw [cosh_dist', hzre, hzim, hyo]
    field_simp
    linear_combination -y ^ 2 * hH2
  have hpre : (polar o z).re = H * w.re := by
    rw [polar_re, hzre, hzim, hyo]
    field_simp
    linear_combination -y ^ 2 * hH2
  have hpim : (polar o z).im = H * w.im := by
    rw [polar_im, hzre, hzim]
    field_simp
    ring
  refine ⟨z, ?_⟩
  rw [klein, hcosh, div_eq_iff (Complex.ofReal_ne_zero.mpr hH.ne')]
  apply Complex.ext
  · rw [hpre, Complex.re_mul_ofReal, mul_comm]
  · rw [hpim, Complex.im_mul_ofReal, mul_comm]

/-- The Klein coordinate maps the upper half-plane bijectively onto the open unit disk. -/
theorem range_klein (o : ℍ) : Set.range (klein o) = Metric.ball 0 1 := by
  ext w
  rw [mem_ball_zero_iff]
  exact ⟨fun ⟨z, hz⟩ => hz ▸ norm_klein_lt_one o z, exists_klein_eq o⟩

/-! ### The regular heptagon -/

/-- The point `vertexC`, regarded as a complex number of modulus one, turned by the angle
`2 π k / 7`. -/
def heptagonNormal (k : ℤ) : ℂ :=
  (vertexC : ℂ) * Complex.exp (k * (2 * (Real.pi / 7) : ℝ) * Complex.I)

/-- The normal directions have modulus one. -/
theorem norm_heptagonNormal (k : ℤ) : ‖heptagonNormal k‖ = 1 := by
  have h : ‖(vertexC : ℂ)‖ = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, coe_re, coe_im]
    linarith [vertexC_normSq]
  have h' : (k * (2 * (Real.pi / 7) : ℝ) : ℂ) = ((k * (2 * (Real.pi / 7)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [heptagonNormal, norm_mul, h, h', Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The regular Euclidean heptagon with centre zero and inradius `√(4 cos (π / 7) ^ 2 - 3)`: the
intersection of the half-planes with the seven outer unit normals `heptagonNormal k`. -/
def regularHeptagon : Set ℂ :=
  {w | ∀ k : Fin 7, (w * conj (heptagonNormal k)).re ≤ √(4 * Real.cos (Real.pi / 7) ^ 2 - 3)}

private theorem inradius_eq : √(4 * Real.cos (Real.pi / 7) ^ 2 - 3) = vertexC.re := by
  rw [vertexC_re, lam]
  congr 1
  ring

private theorem polar_neighbor (k : ℤ) : polar vertexC (neighbor k) =
    (2 * vertexC.re / vertexC.im ^ 2 : ℝ) * heptagonNormal k := by
  have h : polar vertexC (A • vertexC) =
      (2 * vertexC.re / vertexC.im ^ 2 : ℝ) * (vertexC : ℂ) := by
    have hy := vertexC.im_ne_zero
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, polar_re, A_smul_vertexC_re, A_smul_vertexC_im, coe_re]
      field_simp
      ring
    · rw [Complex.im_ofReal_mul, polar_im, A_smul_vertexC_re, A_smul_vertexC_im, coe_im]
      field_simp
      ring
  rw [neighbor, polar_AB_zpow_smul, h, heptagonNormal, mul_assoc]

/-- A point lies in the half-plane of the `k`-th neighbour if and only if its Klein coordinate lies
in the corresponding Euclidean half-plane. -/
theorem dist_le_neighbor_iff (z : ℍ) (k : ℤ) : dist z vertexC ≤ dist z (neighbor k) ↔
    (klein vertexC z * conj (heptagonNormal k)).re ≤ √(4 * Real.cos (Real.pi / 7) ^ 2 - 3) := by
  have hfac : 0 < 2 * vertexC.re / vertexC.im ^ 2 :=
    div_pos (mul_pos two_pos vertexC_re_pos) (pow_pos vertexC.im_pos 2)
  have hy := vertexC.im_ne_zero
  have hκ : Real.cosh (dist vertexC (A • vertexC)) - 1 =
      2 * vertexC.re / vertexC.im ^ 2 * vertexC.re := by
    rw [cosh_dist_vertexC_A, ← vertexC_im_sq]
    field_simp
    linear_combination vertexC_im_sq - 2 * vertexC_normSq
  rw [dist_le_iff_klein, polar_neighbor, dist_neighbor, hκ, map_mul, Complex.conj_ofReal,
    mul_left_comm, Complex.re_ofReal_mul, inradius_eq, mul_le_mul_iff_right₀ hfac]

/-- In the Klein coordinate at `vertexC`, the Dirichlet cell of the triangle group is the regular
heptagon. -/
theorem mem_dirichletCell_iff_klein (z : ℍ) :
    z ∈ dirichletCell triangleGroup vertexC ↔ klein vertexC z ∈ regularHeptagon := by
  rw [dirichletCell_eq_heptagon, heptagon, Set.mem_iInter]
  exact forall_congr' fun k => dist_le_neighbor_iff z k

private theorem norm_lt_one_of_mem_regularHeptagon {w : ℂ} (hw : w ∈ regularHeptagon) :
    ‖w‖ < 1 := by
  by_contra! h
  have hpos : 0 < ‖w‖ := by linarith
  set t : ℝ := 3 / 5 / ‖w‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 := by
    rw [ht, div_le_one hpos]
    linarith
  have hnorm : ‖(t : ℂ) * w‖ = 3 / 5 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, ht, div_mul_cancel₀ _ hpos.ne']
  have hmem : (t : ℂ) * w ∈ regularHeptagon := by
    intro k
    rw [mul_assoc, Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left (hw k) ht0).trans
      (mul_le_of_le_one_left (Real.sqrt_nonneg _) ht1)
  obtain ⟨z, hz⟩ := exists_klein_eq vertexC (w := t * w) (by rw [hnorm]; norm_num)
  have hcell : z ∈ heptagon := by
    rw [← dirichletCell_eq_heptagon, mem_dirichletCell_iff_klein, hz]
    exact hmem
  have h₁ := cosh_dist_sq_le hcell
  have h₂ := norm_klein_sq vertexC z
  have hH := pow_pos (Real.cosh_pos (dist vertexC z)) 2
  rw [hz, hnorm, eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', inv_eq_iff_eq_inv] at h₂
  rw [dist_comm, h₂] at h₁
  norm_num at h₁
  linarith [lam_sq_lt]

/-- The Klein coordinate maps the Dirichlet cell onto the regular heptagon. -/
theorem klein_image_dirichletCell :
    klein vertexC '' dirichletCell triangleGroup vertexC = regularHeptagon := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_dirichletCell_iff_klein z).mp hz
  · intro hw
    obtain ⟨z, rfl⟩ := exists_klein_eq vertexC (norm_lt_one_of_mem_regularHeptagon hw)
    exact ⟨z, (mem_dirichletCell_iff_klein z).mpr hw, rfl⟩

end TriangleGroup237
