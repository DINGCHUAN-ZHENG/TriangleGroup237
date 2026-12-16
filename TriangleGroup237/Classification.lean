/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import TriangleGroup237.Elliptic

/-!
# Classification of the elements

An element of the triangle group different from `1` and `-1` is either elliptic, and then conjugate
into a vertex stabilizer, or hyperbolic with trace at least `lam ^ 2 - 1` in absolute value. The
predicates `Matrix.IsElliptic` and `Matrix.IsHyperbolic` are those of Mathlib. We deduce that the
elements of finite order are exactly the elements with a fixed point in the upper half-plane, and
that the group is infinite.
-/

@[expose] public section

namespace TriangleGroup237

open Matrix (SpecialLinearGroup)
open UpperHalfPlane
open scoped MatrixGroups

/-! ### General facts about `SL(2, ℝ)` -/

/-- The discriminant of an element of `SL(2, ℝ)`. -/
theorem discr_eq (g : SL(2, ℝ)) : g.val.discr = g.val.trace ^ 2 - 4 := by
  rw [Matrix.discr_fin_two, g.det_coe, mul_one]

/-- An element of `SL(2, ℝ)` is elliptic if and only if its trace is less than two in absolute
value. -/
theorem isElliptic_iff (g : SL(2, ℝ)) : g.val.IsElliptic ↔ |g.val.trace| < 2 := by
  rw [Matrix.IsElliptic, discr_eq, sub_neg, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_two]

/-- An element of `SL(2, ℝ)` is hyperbolic if and only if its trace is greater than two in absolute
value. -/
theorem isHyperbolic_iff (g : SL(2, ℝ)) : g.val.IsHyperbolic ↔ 2 < |g.val.trace| := by
  rw [Matrix.IsHyperbolic, discr_eq, sub_pos, show (4 : ℝ) = 2 ^ 2 by norm_num, sq_lt_sq, abs_two]

/-- An elliptic element of `SL(2, ℝ)` has a fixed point in the upper half-plane. -/
theorem exists_fixed_of_isElliptic {g : SL(2, ℝ)} (hg : g.val.IsElliptic) : ∃ z : ℍ, g • z = z := by
  have hdet : 0 < (g : GL (Fin 2) ℝ).val.det := by
    change 0 < g.val.det
    rw [g.det_coe]
    exact one_pos
  refine ⟨fixedPt (g : GL (Fin 2) ℝ) hg, ?_⟩
  have h := (gl_smul_eq_self_iff_eq_fixedPt hdet hg).mpr rfl
  ext1
  have h' := congrArg UpperHalfPlane.coe h
  rw [coe_smul_of_det_pos hdet] at h'
  exact (coe_smul_eq g _).trans h'

/-- A hyperbolic element of `SL(2, ℝ)` has infinite order, because squaring increases the absolute
value of its trace. -/
theorem not_isOfFinOrder_of_isHyperbolic {g : SL(2, ℝ)} (hg : g.val.IsHyperbolic) :
    ¬IsOfFinOrder g := by
  intro hfin
  rw [isHyperbolic_iff] at hg
  obtain ⟨h, hh, hmax⟩ := Set.exists_max_image (Subgroup.zpowers g : Set SL(2, ℝ))
    (fun h => |h.val.trace|) hfin.finite_zpowers ⟨g, Subgroup.mem_zpowers g⟩
  have h₁ : 2 < |h.val.trace| := hg.trans_le (hmax g (Subgroup.mem_zpowers g))
  have h₂ := hmax (h ^ 2) (pow_mem hh 2)
  have h₃ : (h ^ 2).val.trace = |h.val.trace| ^ 2 - 2 := by
    rw [SpecialLinearGroup.coe_pow, coe_sq_eq, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
      Matrix.trace_one, sq_abs, Fintype.card_fin]
    ring
  have h₄ := le_abs_self (h ^ 2).val.trace
  nlinarith

/-! ### Elements of the triangle group -/

/-- The commutator of `A * B` and `A` is hyperbolic. -/
theorem isHyperbolic_commutator : ((A * B) * A * (A * B)⁻¹ * A⁻¹).val.IsHyperbolic := by
  rw [isHyperbolic_iff, trace_commutator]
  exact lt_of_lt_of_le (by linarith [lt_lam_sq]) (le_abs_self _)

/-- The triangle group is infinite. -/
instance infinite_triangleGroup : Infinite triangleGroup := by
  refine not_finite_iff_infinite.mp fun _ => ?_
  refine not_isOfFinOrder_of_isHyperbolic isHyperbolic_commutator ?_
  exact triangleGroup.subtype.isOfFinOrder (isOfFinOrder_of_finite ⟨_, commutator_mem⟩)

/-- Every element of the triangle group is `1` or `-1`, or is elliptic and conjugate in the
triangle group to a power of `A`, of `B` or of `A * B`, or is hyperbolic with trace of absolute
value at least `lam ^ 2 - 1`. -/
theorem trichotomy {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) : (g = 1 ∨ g = -1) ∨
    (g.val.IsElliptic ∧ ∃ k ∈ triangleGroup, k⁻¹ * g * k ∈ Subgroup.zpowers A ∨
      k⁻¹ * g * k ∈ Subgroup.zpowers B ∨ k⁻¹ * g * k ∈ Subgroup.zpowers (A * B)) ∨
    (g.val.IsHyperbolic ∧ lam ^ 2 - 1 ≤ |g.val.trace|) := by
  rcases lt_trichotomy |g.val.trace| 2 with h | h | h
  · have hell := (isElliptic_iff g).mpr h
    obtain ⟨z, hz⟩ := exists_fixed_of_isElliptic hell
    exact Or.inr (Or.inl ⟨hell, exists_conj_mem_zpowers hg hz⟩)
  · exact Or.inl (eq_one_or_eq_neg_one_of_abs_trace_eq_two hg h)
  · exact Or.inr (Or.inr ⟨(isHyperbolic_iff g).mpr h, trace_gap hg h⟩)

/-- An element of the triangle group has finite order if and only if it has a fixed point in the
upper half-plane. -/
theorem isOfFinOrder_iff {g : SL(2, ℝ)} (hg : g ∈ triangleGroup) :
    IsOfFinOrder g ↔ ∃ z : ℍ, g • z = z := by
  constructor
  · intro hfin
    rcases trichotomy hg with (rfl | rfl) | ⟨h, -⟩ | ⟨h, -⟩
    · exact ⟨I, one_smul _ _⟩
    · exact ⟨I, SL_neg_one_smul _⟩
    · exact exists_fixed_of_isElliptic h
    · exact absurd hfin (not_isOfFinOrder_of_isHyperbolic h)
  · rintro ⟨z, hz⟩
    obtain ⟨k, -, h⟩ := exists_conj_mem_zpowers hg hz
    have key {x : SL(2, ℝ)} (hx : 0 < orderOf x) (hmem : k⁻¹ * g * k ∈ Subgroup.zpowers x) :
        IsOfFinOrder g := by
      have h₁ : IsOfFinOrder (k⁻¹ * g * k) := by
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hmem
        exact hj ▸ (orderOf_pos_iff.mp hx).zpow
      have h₂ : IsOfFinOrder (k * (k⁻¹ * g * k) * k⁻¹) :=
        (MulAut.conj k).toMonoidHom.isOfFinOrder h₁
      have e : k * (k⁻¹ * g * k) * k⁻¹ = g := by group
      rwa [e] at h₂
    rcases h with h | h | h
    · exact key (by rw [orderOf_A]; norm_num) h
    · exact key (by rw [orderOf_B]; norm_num) h
    · exact key (by rw [orderOf_AB]; norm_num) h

end TriangleGroup237
