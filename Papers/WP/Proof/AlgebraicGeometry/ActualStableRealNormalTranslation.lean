import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalBoundaryActive

/-! Deck translation preserves first-contact order and acts freely on distinct labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods

theorem same.length {A B : SL(2, ℝ)} (h : same A B) :
    translationLength A = translationLength B := by
  rcases h with rfl|rfl
  · rfl
  exact translationLength_neg _

theorem same.shift {g : G} {x : ℝ} (h : same (matrix o ho i g) (diagonal x)) :
    translationLength g.val = |x| := by
  have he := (same.length h).trans (translationLength_diagonal _)
  have h' := translationLength_conjugate (g : SL(2, ℝ)) (wallFrame U o ho i)⁻¹
  rw [inv_inv] at h'
  exact h'.symm.trans he

theorem root_free [IsCancelSMul G ℍ] (hb : LocallyGeodesicBoundary U) {g : G}
    {x : ℝ} (ha : same (matrix o ho i g) (diagonal x)) (hx : x ≠ 0)
    (j : BoundaryWall U) (hn : i ≠ j) : move hG g j ≠ j := by
  intro h
  let P := wallFrame U o ho i
  let Q := wallFrame U o ho j
  obtain ⟨r, hr⟩ := shift_of_line_preserved G _ (isometry_conjugateAxis Q) g (fun t => by
    have he : (g : SL(2, ℝ)) • conjugateAxis Q t ∈ (move hG g j).val :=
      ⟨_, start_mem o ho j t, rfl⟩
    rw [h, ← (wallFrame_spec U o ho j).1] at he
    exact he)
  have he := (same.shift o ho j (axis_matrix_shift o ho j _ _ hr)).symm.trans
    (same.shift o ho i ha)
  let z := conjugateAxis Q 0
  have hz : dist z (g • z) = |x| := by
    change dist (conjugateAxis Q 0) ((g : SL(2, ℝ)) • conjugateAxis Q 0) = _
    rw [hr, (isometry_conjugateAxis Q).dist_eq, Real.dist_eq, zero_add, zero_sub, abs_neg]
    exact he
  have hi : P⁻¹ • z ∈ range axis := by
    apply (Uniqueness.diagonal_minimum_iff x hx _).mp
    rw [← ha.applied]
    change dist _ ((P⁻¹ * (g : SL(2, ℝ)) * P) • (P⁻¹ • z)) = _
    rw [mul_smul, smul_inv_smul, mul_smul, (isometry_smul ℍ P⁻¹).dist_eq]
    exact hz
  obtain ⟨s, hs⟩ := hi
  have hi' : z ∈ i.val := (eq_inv_smul_iff.mp hs) ▸ start_mem o ho i s
  exact Set.disjoint_left.mp (boundaryWall_disjoint U hb _ _ hn) hi' (start_mem o ho j 0)

theorem ray_shift {g : G} {x : ℝ} (ha : same (matrix o ho i g) (diagonal x)) (s v : ℝ) :
    g • ray o ho i s v = ray o ho i (s + x) v := by
  have he : matrix o ho i g • fermiPoint v s = fermiPoint v (s + x) := by
    rw [ha.applied, diagonal_smul]
    apply UpperHalfPlane.ext_re_im
    · rw [UpperHalfPlane.pos_real_re]
      change Real.exp x * (Real.exp s * Real.sinh v / Real.cosh v) =
        Real.exp (s + x) * Real.sinh v / Real.cosh v
      rw [Real.exp_add]
      ring
    rw [UpperHalfPlane.pos_real_im]
    change Real.exp x * (Real.exp s / Real.cosh v) = Real.exp (s + x) / Real.cosh v
    rw [Real.exp_add]
    ring
  rw [matrix, mul_smul, mul_smul, inv_smul_eq_iff] at he
  exact he

end WP.Geometry.HyperbolicGaps.Normal
