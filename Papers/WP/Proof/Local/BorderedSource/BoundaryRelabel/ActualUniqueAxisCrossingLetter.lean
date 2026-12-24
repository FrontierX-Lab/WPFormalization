import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualAxisSingleCrossingPeriod
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuffNamedSideGerm

/-! A uniquely crossing actual projected geodesic determines the
literal directed stable letter of the original cut. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN

/-- A single projected intersection and positive physical crossing
direction determine the actual stable letter on the original named sides. -/
theorem actual_unique_positive_axis_crossing_stable_letter
    {Γ : SurfaceGroup} {a : PSLAxis Γ} (D : CutSides a) (b : PSLAxis Γ)
    (ha : InjOn (projection Γ ∘ a.axis) (Ico 0 a.period))
    (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period))
    (hOne : ((projection Γ '' range a.axis) ∩ (projection Γ '' range b.axis)).Subsingleton)
    (t : ℝ) (ht : b.axis t ∈ FN.axisWall a)
    (hDir : (∀ u < t, (D.normalization⁻¹ • b.axis u).re < 0) ∧
      ∀ u > t, 0 < (D.normalization⁻¹ • b.axis u).re) :
    ∃ S : NonseparatingSides D, S.stableLetter = b.deck := by
  obtain ⟨U, hU, htU, hCover⟩ := actual_simple_cuff_named_side_germ D ha (b.axis t) ht
  obtain ⟨ε, hε, hSub⟩ := Metric.mem_nhds_iff.mp
    ((hU.preimage b.isometry.continuous).mem_nhds htU)
  let δ := min ε b.period / 4
  have hδ : 0 < δ := div_pos (lt_min hε b.period_pos) (by norm_num)
  have hδε : δ < ε := by dsimp [δ]; linarith [min_le_left ε b.period]
  have hδp : 2 * δ < b.period := by
    dsimp [δ]
    linarith [min_le_right ε b.period, b.period_pos]
  let s := t - δ
  let v := t + δ
  have hsU : b.axis s ∈ U := by
    apply hSub
    rw [mem_ball, Real.dist_eq, show s - t = -δ by dsimp [s]; ring,
      abs_neg, abs_of_pos hδ]
    exact hδε
  have hvU : b.axis v ∈ U := by
    apply hSub
    rw [mem_ball, Real.dist_eq, show v - t = δ by dsimp [v]; ring, abs_of_pos hδ]
    exact hδε
  let χ (z : ℍ) := (D.normalization⁻¹ • z).re
  have hz {z : ℍ} (h : z ∈ FN.axisWall a) : χ z = 0 := by
    obtain ⟨u, rfl⟩ := h
    change (D.normalization⁻¹ • a.axis u).re = 0
    rw [D.normalizedAxis, inv_smul_smul, WP.Geometry.HyperbolicModel.Axial.axis_re]
  have hs : χ (b.axis s) < 0 := hDir.1 _ (sub_lt_self _ hδ)
  have hv : 0 < χ (b.axis v) := hDir.2 _ (lt_add_of_pos_right _ hδ)
  have hL : b.axis s ∈ FN.componentRegion a D.left := by
    rcases hCover hsU with (hW | hL) | hR
    · exact (hs.ne (hz hW)).elim
    · exact hL
    · obtain ⟨z, hz, hZ⟩ := D.rightSide hR
      change 0 < z.re at hz
      rw [← hZ] at hs
      change (D.normalization⁻¹ • (D.normalization • z)).re < 0 at hs
      rw [inv_smul_smul] at hs
      exact (hz.not_gt hs).elim
  have hR : b.axis v ∈ FN.componentRegion a D.right := by
    rcases hCover hvU with (hW | hL) | hR
    · exact (hv.ne' (hz hW)).elim
    · obtain ⟨z, hz, hZ⟩ := D.leftSide hL
      change z.re < 0 at hz
      rw [← hZ] at hv
      change 0 < (D.normalization⁻¹ • (D.normalization • z)).re at hv
      rw [inv_smul_smul] at hv
      exact (hv.not_gt hz).elim
    · exact hR
  have hCross : b.axis t ∈ FN.translatedWalls a := by
    exact mem_iUnion.mpr ⟨(1 : Deck Γ), b.axis t, ht, by simp⟩
  have hTail : ∀ r ∈ Icc v (s + b.period), b.axis r ∈ FN.cutComplement a := by
    intro r hr
    have hrt : t < r := (lt_add_of_pos_right t hδ).trans_le hr.1
    have hWithin : |r-t| < b.period := by
      rw [abs_of_pos (sub_pos.mpr hrt)]
      dsimp [s] at hr
      linarith [hr.2]
    exact actual_unique_axis_crossing_avoids_other_walls a b hb hOne t hCross r hWithin hrt.ne'
  have hTime : v ≤ s + b.period := by dsimp [v, s]; linarith
  exact actual_single_crossing_axis_selects_stable_letter D b s v hTime hL hR hTail

end WP.V5.Local.BorderedSource
