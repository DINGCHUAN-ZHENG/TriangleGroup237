/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
public import TriangleGroup237.Traces

/-!
# Discreteness of the (2,3,7) triangle group

The trace is continuous on `SL(2, ℝ)`. By the classification of small traces, an element of the
triangle group whose trace is close to two has trace two, hence is the identity. This proves that
the triangle group is discrete, so it is a Fuchsian group. Mathlib then shows that it acts properly
discontinuously on the upper half-plane.
-/

@[expose] public section

namespace TriangleGroup237

open Matrix UpperHalfPlane
open scoped MatrixGroups

/-- The triangle group is a discrete subgroup of `SL(2, ℝ)`. -/
instance discreteTopology_triangleGroup : DiscreteTopology triangleGroup := by
  apply discreteTopology_of_isOpen_singleton_one
  have hval : Continuous fun g : SL(2, ℝ) => g.val.trace := continuous_subtype_val.matrix_trace
  have hcont : Continuous fun g : triangleGroup => g.val.val.trace :=
    hval.comp continuous_subtype_val
  convert (isOpen_Ioo (a := (19 / 10 : ℝ)) (b := 21 / 10)).preimage hcont using 1
  ext g
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Ioo]
  constructor
  · rintro rfl
    norm_num
  · rintro ⟨h₁, h₂⟩
    have habs : |g.val.val.trace| = g.val.val.trace := abs_of_pos (by linarith)
    have hmem := trace_classification g.prop (by rw [habs]; linarith)
    simp only [habs, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    have htwo : g.val.val.trace = 2 := by
      rcases hmem with h | h | h | h | h | h | h <;>
        linarith [lt_lam, lam_lt, lt_lam_sq, lam_sq_lt]
    exact Subtype.ext (eq_one_of_trace_eq_two g.prop htwo)

/-- The triangle group is a closed subset of `SL(2, ℝ)`. -/
theorem isClosed_triangleGroup : IsClosed (triangleGroup : Set SL(2, ℝ)) :=
  Subgroup.isClosed_of_discreteTopology

/-- The triangle group acts properly discontinuously on the upper half-plane. -/
theorem properlyDiscontinuousSMul_triangleGroup : ProperlyDiscontinuousSMul triangleGroup ℍ :=
  inferInstance

/-- Only finitely many elements of a discrete group move a given point into a given ball. -/
theorem finite_dist_smul_le (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] (z w : ℍ) (r : ℝ) :
    {g : Γ | dist (g.val • z) w ≤ r}.Finite := by
  refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
    (isCompact_singleton (x := z)) (isCompact_closedBall w r)).subset fun g hg => ?_
  exact (⟨g.val • z, ⟨z, rfl, rfl⟩, hg⟩ : ((g • ·) '' {z} ∩ Metric.closedBall w r).Nonempty)

end TriangleGroup237
