/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import TriangleGroup237.Discrete
public import TriangleGroup237.Neighbors

/-!
# The Dirichlet cell at the vertex of order seven

For a subgroup `Γ` of `SL(2, ℝ)` and a point `o`, the set `dirichletCell Γ o` consists of the points
that are at least as close to `o` as to every other point of the orbit of `o`. For the (2,3,7)
triangle group and `o = vertexC` we prove that this cell is compact, that it is the intersection of
exactly seven half-planes, and that its translates cover the upper half-plane.

The point `vertexC` has a nontrivial stabilizer, and the cell is invariant under the stabilizer of
its centre by `smul_mem_dirichletCell_iff`. So the cell is not a fundamental domain.
-/

@[expose] public section

noncomputable section

namespace TriangleGroup237

open Matrix UpperHalfPlane
open scoped MatrixGroups ComplexConjugate

/-! ### Dirichlet cells of discrete groups -/

/-- The Dirichlet cell of a subgroup `Γ` of `SL(2, ℝ)` at `o`: the points that are at least as
close to `o` as to every point of the orbit of `o`. -/
def dirichletCell (Γ : Subgroup SL(2, ℝ)) (o : ℍ) : Set ℍ :=
  {z | ∀ g ∈ Γ, dist z o ≤ dist z (g • o)}

/-- A Dirichlet cell is closed. -/
theorem isClosed_dirichletCell (Γ : Subgroup SL(2, ℝ)) (o : ℍ) : IsClosed (dirichletCell Γ o) := by
  have h : dirichletCell Γ o = ⋂ g ∈ Γ, {z | dist z o ≤ dist z (g • o)} := by
    ext z
    simp [dirichletCell]
  rw [h]
  exact isClosed_biInter fun g _ =>
    isClosed_le (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)

/-- The centre belongs to its Dirichlet cell. -/
theorem self_mem_dirichletCell (Γ : Subgroup SL(2, ℝ)) (o : ℍ) : o ∈ dirichletCell Γ o := by
  intro g _
  rw [dist_self]
  exact dist_nonneg

/-- A Dirichlet cell is invariant under the elements of the group that fix its centre. -/
theorem smul_mem_dirichletCell_iff {Γ : Subgroup SL(2, ℝ)} {o z : ℍ} {g : SL(2, ℝ)} (hg : g ∈ Γ)
    (hfix : g • o = o) : g • z ∈ dirichletCell Γ o ↔ z ∈ dirichletCell Γ o := by
  have key {h : SL(2, ℝ)} {w : ℍ} (hh : h ∈ Γ) (ho : h • o = o) (hw : w ∈ dirichletCell Γ o) :
      h • w ∈ dirichletCell Γ o := by
    intro u hu
    have h₁ := hw (h⁻¹ * u) (mul_mem (inv_mem hh) hu)
    rw [mul_smul, ← dist_smul h w o, ← dist_smul h w, smul_inv_smul, ho] at h₁
    exact h₁
  refine ⟨fun h => ?_, key hg hfix⟩
  have h₁ := key (inv_mem hg) (by rw [inv_smul_eq_iff, hfix]) h
  rwa [inv_smul_smul] at h₁

/-- The translates of a Dirichlet cell of a discrete group cover the upper half-plane. -/
theorem exists_inv_smul_mem_dirichletCell (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    (o z : ℍ) : ∃ g ∈ Γ, g⁻¹ • z ∈ dirichletCell Γ o := by
  have hfin := finite_dist_smul_le Γ o z (dist o z)
  have h1 : dist ((1 : Γ).val • o) z ≤ dist o z := by rw [OneMemClass.coe_one, one_smul]
  obtain ⟨g, -, hmin⟩ :=
    Set.exists_min_image _ (fun g : Γ => dist (g.val • o) z) hfin ⟨(1 : Γ), h1⟩
  have hall (u : Γ) : dist (g.val • o) z ≤ dist (u.val • o) z := by
    by_cases hu : dist (u.val • o) z ≤ dist o z
    · exact hmin u hu
    · exact ((hmin 1 h1).trans h1).trans (not_le.mp hu).le
  refine ⟨g.val, g.prop, fun u hu => ?_⟩
  have h₁ := dist_smul g.val (g.val⁻¹ • z) o
  have h₂ := dist_smul g.val (g.val⁻¹ • z) (u • o)
  rw [smul_inv_smul] at h₁ h₂
  rw [← h₁, ← h₂, dist_comm z, dist_comm z, ← mul_smul]
  have h₃ := hall (g * ⟨u, hu⟩)
  rwa [Subgroup.coe_mul] at h₃

/-! ### The seven half-planes -/

/-- The intersection of the seven half-planes bounded by the perpendicular bisectors between
`vertexC` and its neighbours. -/
def heptagon : Set ℍ := ⋂ k : Fin 7, {z | dist z vertexC ≤ dist z (neighbor k)}

/-- Membership in the heptagon gives the inequality for every integral index. -/
theorem dist_le_of_mem_heptagon {z : ℍ} (hz : z ∈ heptagon) (k : ℤ) :
    dist z vertexC ≤ dist z (neighbor k) := by
  have hlt : (k % 7).toNat < 7 := by omega
  have h := Set.mem_iInter.mp hz ⟨(k % 7).toNat, hlt⟩
  have he : neighbor ((k % 7).toNat : ℤ) = neighbor k := by
    rw [neighbor_eq_iff]
    omega
  rw [← he]
  exact h

/-- The circumradius bound: a point of the heptagon at distance `d` from the centre satisfies
`3 * (4 - lam ^ 2) * cosh d ^ 2 ≤ lam ^ 2`. Equality holds at the vertices of order three, see
`cosh_dist_vertexB`. -/
theorem cosh_dist_sq_le {z : ℍ} (hz : z ∈ heptagon) :
    3 * (4 - lam ^ 2) * Real.cosh (dist z vertexC) ^ 2 ≤ lam ^ 2 := by
  obtain ⟨k, hk⟩ := exists_rotate_near z (A • vertexC)
  have hle := (Real.cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mpr
    (dist_le_of_mem_heptagon hz k)
  rw [cosh_dist_eq_sub_polar vertexC z (neighbor k), dist_neighbor, dist_comm z] at hle
  change _ ≤ (polar vertexC z * conj (polar vertexC (neighbor k))).re at hk
  have hz2 := norm_polar_sq vertexC z
  have hw2 := norm_polar_sq vertexC (A • vertexC)
  have hpos : 0 < 4 - lam ^ 2 := by linarith [lam_sq_lt]
  have hD : Real.cosh (dist vertexC (A • vertexC)) * (4 - lam ^ 2) = lam ^ 2 - 2 := by
    rw [cosh_dist_vertexC_A, div_mul_cancel₀ _ hpos.ne']
  rw [dist_comm z]
  set D := Real.cosh (dist vertexC (A • vertexC))
  set H := Real.cosh (dist vertexC z)
  set x := ‖polar vertexC z‖
  set y := ‖polar vertexC (A • vertexC)‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have hD1 : 1 < D := by
    have : 1 * (4 - lam ^ 2) < D * (4 - lam ^ 2) := by linarith [lt_lam_sq]
    exact lt_of_mul_lt_mul_right this hpos.le
  have h₁ : x * y * (lam / 2) ≤ H * (D - 1) := by linarith
  have h₂ : (x * y * (lam / 2)) ^ 2 ≤ (H * (D - 1)) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg hx hy) (by linarith [lam_pos])) h₁ 2
  have h₃ : (D - 1) * ((H ^ 2 - 1) * (D + 1) * lam ^ 2) ≤ (D - 1) * (4 * H ^ 2 * (D - 1)) := by
    calc (D - 1) * ((H ^ 2 - 1) * (D + 1) * lam ^ 2) = 4 * (x * y * (lam / 2)) ^ 2 := by
          rw [mul_pow, mul_pow, hz2, hw2]
          ring
      _ ≤ 4 * (H * (D - 1)) ^ 2 := by linarith
      _ = (D - 1) * (4 * H ^ 2 * (D - 1)) := by ring
  have h₄ := mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left h₃ (by linarith)) hpos.le
  linear_combination h₄ / 2 + (2 * H ^ 2 - (H ^ 2 - 1) * lam ^ 2 / 2) * hD

/-- For a point of the heptagon, twice the distance from the centre is smaller than the distances
in the second case of `dist_vertexC_gap`. -/
theorem cosh_two_mul_dist_lt {z : ℍ} (hz : z ∈ heptagon) :
    Real.cosh (2 * dist z vertexC) < (5 - lam ^ 2) / (4 - lam ^ 2) := by
  have h := cosh_dist_sq_le hz
  rw [lt_div_iff₀ (by linarith [lam_sq_lt]), Real.cosh_two_mul, Real.sinh_sq]
  linarith [lam_sq_lt]

/-- The Dirichlet cell of the triangle group at `vertexC` is the intersection of seven
half-planes. -/
theorem dirichletCell_eq_heptagon : dirichletCell triangleGroup vertexC = heptagon := by
  apply Set.Subset.antisymm
  · intro z hz
    refine Set.mem_iInter.mpr fun k => ?_
    have h := hz _ (AB_zpow_mul_A_mem k)
    rwa [← neighbor_eq_smul] at h
  · intro z hz g hg
    by_cases hne : g • vertexC = vertexC
    · rw [hne]
    rcases dist_vertexC_gap hg hne with h | h
    · obtain ⟨k, hk⟩ := exists_eq_neighbor hg h
      rw [hk]
      exact dist_le_of_mem_heptagon hz k
    · have hlt := (Real.cosh_strictMonoOn.lt_iff_lt
        (mul_nonneg two_pos.le dist_nonneg) dist_nonneg).mp ((cosh_two_mul_dist_lt hz).trans h)
      linarith [dist_triangle_left vertexC (g • vertexC) z]

/-- The heptagon is contained in the open ball around its centre that reaches to the
neighbours. -/
theorem dist_lt_of_mem_heptagon {z : ℍ} (hz : z ∈ heptagon) :
    dist z vertexC < dist vertexC (A • vertexC) := by
  rw [← Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg dist_nonneg, cosh_dist_vertexC_A]
  have hpos : 0 < 4 - lam ^ 2 := by linarith [lam_sq_lt]
  have h := mul_le_mul_of_nonneg_right (cosh_dist_sq_le hz) hpos.le
  rw [lt_div_iff₀ hpos]
  refine lt_of_pow_lt_pow_left₀ 2 (by linarith [lt_lam_sq]) ?_
  nlinarith [lt_lam_sq, lam_sq_lt]

/-- The Dirichlet cell of the triangle group at `vertexC` is compact. -/
theorem isCompact_dirichletCell : IsCompact (dirichletCell triangleGroup vertexC) := by
  refine (isCompact_closedBall vertexC (dist vertexC (A • vertexC))).of_isClosed_subset
    (isClosed_dirichletCell _ _) fun z hz => ?_
  rw [dirichletCell_eq_heptagon] at hz
  exact (dist_lt_of_mem_heptagon hz).le

/-- The translates of the compact Dirichlet cell cover the upper half-plane. -/
theorem iUnion_smul_dirichletCell :
    ⋃ g : triangleGroup, (g.val • ·) '' dirichletCell triangleGroup vertexC = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨g, hg, hz⟩ := exists_inv_smul_mem_dirichletCell triangleGroup vertexC z
  exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, g⁻¹ • z, hz, smul_inv_smul g z⟩

/-- The fixed point of `A` belongs to the Dirichlet cell at `vertexC`: it is the midpoint between
`vertexC` and the neighbour `A • vertexC`. -/
theorem vertexA_mem_dirichletCell : vertexA ∈ dirichletCell triangleGroup vertexC := by
  have hmid : 2 * dist vertexA vertexC = dist vertexC (A • vertexC) := by
    apply Real.cosh_strictMonoOn.injOn (mul_nonneg two_pos.le dist_nonneg) dist_nonneg
    have hpos : (4 - lam ^ 2) ≠ 0 := by linarith [lam_sq_lt]
    rw [Real.cosh_two_mul, Real.sinh_sq, cosh_dist_vertexA, cosh_dist_vertexC_A, div_pow,
      vertexC_im_sq]
    field_simp
    ring
  intro g hg
  by_cases hne : g • vertexC = vertexC
  · rw [hne]
  · linarith [dist_vertexC_A_le hg hne, dist_triangle_left vertexC (g • vertexC) vertexA]

/-! ### Cocompactness -/

/-- The quotient of the upper half-plane by the triangle group is compact. -/
instance compactSpace_orbitQuotient :
    CompactSpace (MulAction.orbitRel.Quotient triangleGroup ℍ) := by
  have hsurj : (Quotient.mk (MulAction.orbitRel triangleGroup ℍ)) ''
      dirichletCell triangleGroup vertexC = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    induction q using Quotient.inductionOn with | h z => ?_
    obtain ⟨g, hg, hz⟩ := exists_inv_smul_mem_dirichletCell triangleGroup vertexC z
    exact ⟨g⁻¹ • z, hz, Quotient.sound ⟨⟨g⁻¹, inv_mem hg⟩, rfl⟩⟩
  exact ⟨hsurj ▸ isCompact_dirichletCell.image continuous_quotient_mk'⟩

/-- The triangle group is cocompact in `SL(2, ℝ)`. -/
instance compactSpace_quotient : CompactSpace (SL(2, ℝ) ⧸ triangleGroup) := by
  have hproper : IsCompact ((fun p : SL(2, ℝ) × ℍ => (p.1 • p.2, p.2)) ⁻¹'
      (dirichletCell triangleGroup vertexC ×ˢ {vertexC})) :=
    ProperSMul.isProperMap_smul_pair.isCompact_preimage
      (isCompact_dirichletCell.prod isCompact_singleton)
  have hcont : Continuous fun p : SL(2, ℝ) × ℍ =>
      (QuotientGroup.mk p.1⁻¹ : SL(2, ℝ) ⧸ triangleGroup) :=
    continuous_quotient_mk'.comp continuous_fst.inv
  have hsurj : (fun p : SL(2, ℝ) × ℍ => (QuotientGroup.mk p.1⁻¹ : SL(2, ℝ) ⧸ triangleGroup)) ''
      ((fun p : SL(2, ℝ) × ℍ => (p.1 • p.2, p.2)) ⁻¹'
        (dirichletCell triangleGroup vertexC ×ˢ {vertexC})) = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    induction q using QuotientGroup.induction_on with | H x => ?_
    obtain ⟨g, hg, hz⟩ := exists_inv_smul_mem_dirichletCell triangleGroup vertexC (x⁻¹ • vertexC)
    refine ⟨((x * g)⁻¹, vertexC), ⟨?_, rfl⟩, ?_⟩
    · change (x * g)⁻¹ • vertexC ∈ _
      rwa [_root_.mul_inv_rev, mul_smul]
    · change QuotientGroup.mk ((x * g)⁻¹)⁻¹ = _
      rw [inv_inv, QuotientGroup.mk_mul_of_mem x hg]
  exact ⟨hsurj ▸ hproper.image hcont⟩

/-! ### No half-plane can be omitted -/

/-- The seven half-planes are irredundant: for every index there is a point that violates only the
corresponding inequality. Such a point is the neighbour itself. -/
theorem heptagon_irredundant (j : Fin 7) : ∃ z : ℍ, dist z (neighbor j) < dist z vertexC ∧
    ∀ k : Fin 7, k ≠ j → dist z vertexC ≤ dist z (neighbor k) := by
  refine ⟨neighbor j, ?_, fun k hk => ?_⟩
  · rw [dist_self, dist_pos]
    exact neighbor_ne j
  · have hne : neighbor k ≠ neighbor j := by
      rw [Ne, neighbor_eq_iff]
      omega
    set g := (A * B) ^ (j : ℤ) * A with hg
    set h := (A * B) ^ (k : ℤ) * A with hh
    have hj : neighbor j = g • vertexC := neighbor_eq_smul j
    have hk' : neighbor k = h • vertexC := neighbor_eq_smul k
    have hmem : g⁻¹ * h ∈ triangleGroup :=
      mul_mem (inv_mem (AB_zpow_mul_A_mem j)) (AB_zpow_mul_A_mem k)
    have hle := dist_vertexC_A_le hmem (by
      rw [mul_smul, Ne, inv_smul_eq_iff, ← hj, ← hk']
      exact hne)
    rw [dist_comm, dist_neighbor]
    refine hle.trans_eq ?_
    have hiso := dist_smul g vertexC (g⁻¹ • h • vertexC)
    rw [smul_inv_smul, ← hj, ← hk'] at hiso
    rw [mul_smul, ← hk', hiso]

end TriangleGroup237
