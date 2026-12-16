/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import TriangleGroup237.DirichletCell
public import TriangleGroup237.Stabilizers

/-!
# Overlapping cells and elements with a fixed point

An element of the triangle group maps some point of the Dirichlet cell at `vertexC` to a point of
the same cell if and only if it is a power of `A * B` or a product `(A * B) ^ n * A * (A * B) ^ m`,
see `exists_smul_mem_dirichletCell_iff`. Since the
translates of the cell cover the upper half-plane, every element with a fixed point is conjugate to
one of these, and an elementary computation then conjugates it into one of the three vertex
stabilizers.
-/

@[expose] public section

noncomputable section

namespace TriangleGroup237

open Matrix (SpecialLinearGroup mul_fin_two trace_fin_two_of trace_smul trace_sub)
open UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

/-! ### Overlapping cells -/

/-- If `z` lies in a Dirichlet cell and in its translate by `g`, then it has the same distance from
the two centres. In particular, translates with different centres meet only in points of a
perpendicular bisector. -/
theorem dist_eq_of_mem_dirichletCell {Γ : Subgroup SL(2, ℝ)} {o z : ℍ} {g : SL(2, ℝ)} (hg : g ∈ Γ)
    (hz : z ∈ dirichletCell Γ o) (hgz : g⁻¹ • z ∈ dirichletCell Γ o) :
    dist z (g • o) = dist z o := by
  have h₁ := hz g hg
  have h₂ := hgz g⁻¹ (inv_mem hg)
  rw [dist_smul] at h₂
  have h₃ := dist_smul g (g⁻¹ • z) o
  rw [smul_inv_smul] at h₃
  linarith

private theorem eq_or_eq_of_smul_mem_dirichletCell {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) {z : ℍ}
    (hz : z ∈ dirichletCell triangleGroup vertexC)
    (hgz : g • z ∈ dirichletCell triangleGroup vertexC) :
    (∃ n : ℤ, g = (A * B) ^ n) ∨ ∃ n m : ℤ, g = (A * B) ^ n * A * (A * B) ^ m := by
  by_cases hfix : g • vertexC = vertexC
  · obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (mem_zpowers_AB hg hfix)
    exact Or.inl ⟨n, hn.symm⟩
  right
  have hdist := dist_eq_of_mem_dirichletCell hg hgz (by rwa [inv_smul_smul])
  have hnear : dist vertexC (g • vertexC) = dist vertexC (A • vertexC) := by
    rcases dist_vertexC_gap hg hfix with h | h
    · exact h
    · exfalso
      rw [dirichletCell_eq_heptagon] at hgz
      have hlt := (Real.cosh_strictMonoOn.lt_iff_lt
        (mul_nonneg two_pos.le dist_nonneg) dist_nonneg).mp ((cosh_two_mul_dist_lt hgz).trans h)
      linarith [dist_triangle_left vertexC (g • vertexC) (g • z)]
  obtain ⟨n, hn⟩ := exists_eq_neighbor hg hnear
  have hfix' : (((A * B) ^ n * A)⁻¹ * g) • vertexC = vertexC := by
    rw [mul_smul, hn, neighbor_eq_smul, inv_smul_smul]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_AB (mul_mem (inv_mem (AB_zpow_mul_A_mem n)) hg) hfix')
  exact ⟨n, m, by rw [hm, mul_inv_cancel_left]⟩

/-- An element of the triangle group maps some point of the Dirichlet cell at `vertexC` into the
same cell if and only if it is a power of `A * B` or of the form `(A * B) ^ n * A * (A * B) ^ m`. -/
theorem exists_smul_mem_dirichletCell_iff {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) :
    (∃ z ∈ dirichletCell triangleGroup vertexC, g • z ∈ dirichletCell triangleGroup vertexC) ↔
      (∃ n : ℤ, g = (A * B) ^ n) ∨ ∃ n m : ℤ, g = (A * B) ^ n * A * (A * B) ^ m := by
  have key (n : ℤ) {z : ℍ} : (A * B) ^ n • z ∈ dirichletCell triangleGroup vertexC ↔
      z ∈ dirichletCell triangleGroup vertexC :=
    smul_mem_dirichletCell_iff (zpow_mem AB_mem n) (zpow_smul_of_fixed AB_smul_vertexC n)
  refine ⟨fun ⟨z, hz, hgz⟩ => eq_or_eq_of_smul_mem_dirichletCell hg hz hgz, ?_⟩
  rintro (⟨n, rfl⟩ | ⟨n, m, rfl⟩)
  · exact ⟨vertexA, vertexA_mem_dirichletCell, (key n).mpr vertexA_mem_dirichletCell⟩
  · refine ⟨((A * B) ^ m)⁻¹ • vertexA, ?_, ?_⟩
    · rw [← zpow_neg, key]
      exact vertexA_mem_dirichletCell
    · rw [mul_smul, mul_smul, smul_inv_smul, A_smul_vertexA, key]
      exact vertexA_mem_dirichletCell

/-! ### Some conjugations -/

private theorem A_mul_A : A * A = -1 := by rw [← pow_two, A_sq]

private theorem A_inv : A⁻¹ = -A := by
  rw [inv_eq_iff_mul_eq_one, mul_neg, A_mul_A, neg_neg]

private theorem B_mul_B : B * B = -B⁻¹ := by
  rw [← neg_eq_iff_eq_neg, ← mul_eq_one_iff_eq_inv, neg_mul, ← pow_three', B_cube, neg_neg]

private theorem neg_one_zpow_mem {h : SL(2, ℝ)} {k : ℕ} (hk : h ^ k = -1) (q : ℤ) :
    (-1) ^ q ∈ Subgroup.zpowers h :=
  zpow_mem (hk ▸ pow_mem (Subgroup.mem_zpowers h) k) q

private theorem trace_AB_cube_mul_A : ((A * B) ^ 3 * A).val.trace = 1 - lam ^ 2 := by
  have h : (A * B * A).val.trace = -1 := by
    rw [SpecialLinearGroup.coe_mul, coe_AB, A, mul_fin_two, trace_fin_two_of]
    norm_num
  have h' : ((A * B) ^ 3 * A).val = (lam ^ 2 - 1) • (A * B * A).val - lam • A.val := by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_pow, coe_AB_cube, sub_mul,
      smul_mul_assoc, smul_mul_assoc, one_mul, SpecialLinearGroup.coe_mul (A * B) A]
  rw [h', trace_sub, trace_smul, trace_smul, h, trace_A, smul_eq_mul, smul_eq_mul]
  ring

private theorem not_fixed_cube (w : ℍ) : ((A * B) ^ 3 * A) • w ≠ w := by
  intro h
  have h₁ := abs_trace_le_two_of_fixed h
  rw [trace_AB_cube_mul_A, abs_sub_comm, abs_of_pos (by linarith [lt_lam_sq])] at h₁
  linarith [lt_lam_sq]

/-- An element `(A * B) ^ N * A` with a fixed point is conjugate into a vertex stabilizer. -/
private theorem exists_conj_of_zpow_mul_A (N : ℤ) {w : ℍ} (hw : ((A * B) ^ N * A) • w = w) :
    ∃ k ∈ triangleGroup, k⁻¹ * ((A * B) ^ N * A) * k ∈ Subgroup.zpowers A ∨
      k⁻¹ * ((A * B) ^ N * A) * k ∈ Subgroup.zpowers B ∨
      k⁻¹ * ((A * B) ^ N * A) * k ∈ Subgroup.zpowers (A * B) := by
  obtain ⟨q, r, hr, hr₁, hr₂⟩ : ∃ q r : ℤ, N = 7 * q + r ∧ -3 ≤ r ∧ r ≤ 3 :=
    ⟨(N + 3) / 7, (N + 3) % 7 - 3, by omega, by omega, by omega⟩
  have hN : (A * B) ^ N * A = (-1) ^ q * ((A * B) ^ r * A) := by
    rw [hr, zpow_add, zpow_mul, mul_assoc, show ((A * B) ^ (7 : ℤ)) = -1 from mod_cast AB_pow_seven]
  have hconj (k : SL(2, ℝ)) : k⁻¹ * ((-1) ^ q * ((A * B) ^ r * A)) * k =
      (-1) ^ q * (k⁻¹ * ((A * B) ^ r * A) * k) := by
    have hcomm : Commute ((-1 : SL(2, ℝ)) ^ q) k⁻¹ := (Commute.neg_one_left _).zpow_left q
    simp only [← mul_assoc]
    rw [hcomm.eq]
  have cA := neg_one_zpow_mem A_sq q
  have cB := neg_one_zpow_mem B_cube q
  have cAB := neg_one_zpow_mem AB_pow_seven q
  have hfix : ((A * B) ^ r * A) • w = w := by
    rwa [hN, mul_smul, zpow_smul_of_fixed (SL_neg_one_smul _)] at hw
  simp only [hN, hconj]
  clear hN hconj hw hr
  have mA := Subgroup.mem_zpowers A
  have mB := Subgroup.mem_zpowers B
  have mAB := Subgroup.mem_zpowers (A * B)
  interval_cases r
  · refine absurd ?_ (not_fixed_cube (A • w))
    have h : (A * B) ^ 3 • w = A • w := by
      rw [mul_smul, zpow_neg, inv_smul_eq_iff] at hfix
      exact hfix.symm
    rw [mul_smul, ← mul_smul A, A_mul_A, SL_neg_one_smul, h]
  · refine ⟨B⁻¹, inv_mem B_mem, Or.inr (Or.inr (mul_mem cAB ?_))⟩
    have e : (B⁻¹)⁻¹ * ((A * B) ^ (-2 : ℤ) * A) * B⁻¹ = A⁻¹ * (B * B)⁻¹ := by
      simp only [zpow_neg, zpow_ofNat, pow_two]
      group
    rw [e, B_mul_B, A_inv, inv_neg, inv_inv, neg_mul_neg]
    exact mAB
  · refine ⟨1, one_mem _, Or.inr (Or.inl (mul_mem cB ?_))⟩
    have e : (1 : SL(2, ℝ))⁻¹ * ((A * B) ^ (-1 : ℤ) * A) * 1 = B⁻¹ := by group
    rw [e]
    exact inv_mem mB
  · refine ⟨1, one_mem _, Or.inl (mul_mem cA ?_)⟩
    rw [zpow_zero, inv_one, one_mul, one_mul, mul_one]
    exact mA
  · refine ⟨A, A_mem, Or.inr (Or.inl (mul_mem cB ?_))⟩
    have e : A⁻¹ * ((A * B) ^ (1 : ℤ) * A) * A = B * (A * A) := by group
    rw [e, A_mul_A, mul_neg_one, ← neg_one_mul]
    exact mul_mem (by simpa using neg_one_zpow_mem B_cube 1) mB
  · refine ⟨A * B * A⁻¹, mul_mem AB_mem (inv_mem A_mem), Or.inr (Or.inr (mul_mem cAB ?_))⟩
    have e : (A * B * A⁻¹)⁻¹ * ((A * B) ^ (2 : ℤ) * A) * (A * B * A⁻¹) =
        (A * A) * B * (A * A) * B * A⁻¹ := by
      simp only [zpow_ofNat, pow_two]
      group
    have e' : (-1) * B * (-1) * B * A⁻¹ = (-1) * (A * B)⁻¹ := by
      rw [mul_inv_rev, neg_one_mul, neg_mul_neg, mul_one, B_mul_B, neg_mul, neg_one_mul]
    rw [e, A_mul_A, e']
    exact mul_mem (by simpa using neg_one_zpow_mem AB_pow_seven 1) (inv_mem mAB)
  · exact absurd (mod_cast hfix) (not_fixed_cube w)

/-- Every element of the triangle group with a fixed point in the upper half-plane is conjugate,
inside the triangle group, to a power of `A`, of `B` or of `A * B`. -/
theorem exists_conj_mem_zpowers {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) {z : ℍ}
    (hfix : g • z = z) : ∃ k ∈ triangleGroup, k⁻¹ * g * k ∈ Subgroup.zpowers A ∨
      k⁻¹ * g * k ∈ Subgroup.zpowers B ∨ k⁻¹ * g * k ∈ Subgroup.zpowers (A * B) := by
  obtain ⟨u, hu, hz⟩ := exists_inv_smul_mem_dirichletCell triangleGroup vertexC z
  have hu' : (u⁻¹ * g * u) • u⁻¹ • z = u⁻¹ • z := by
    rw [mul_smul, smul_inv_smul, mul_smul, hfix]
  rcases eq_or_eq_of_smul_mem_dirichletCell (mul_mem (mul_mem (inv_mem hu) hg) hu) hz
    (hu'.symm ▸ hz) with ⟨n, hn⟩ | ⟨n, m, hnm⟩
  · exact ⟨u, hu, Or.inr (Or.inr (hn ▸ zpow_mem (Subgroup.mem_zpowers _) n))⟩
  · have e : (A * B) ^ (m + n) * A = (A * B) ^ m * (u⁻¹ * g * u) * ((A * B) ^ m)⁻¹ := by
      rw [hnm, zpow_add]
      group
    obtain ⟨k, hk, h⟩ := exists_conj_of_zpow_mul_A (m + n) (w := (A * B) ^ m • u⁻¹ • z) (by
      rw [e, mul_smul, inv_smul_smul, mul_smul, hu'])
    refine ⟨u * ((A * B) ^ m)⁻¹ * k, mul_mem (mul_mem hu (inv_mem (zpow_mem AB_mem m))) hk, ?_⟩
    have e' : (u * ((A * B) ^ m)⁻¹ * k)⁻¹ * g * (u * ((A * B) ^ m)⁻¹ * k) =
        k⁻¹ * ((A * B) ^ (m + n) * A) * k := by
      rw [e]
      group
    rwa [e']

end TriangleGroup237
