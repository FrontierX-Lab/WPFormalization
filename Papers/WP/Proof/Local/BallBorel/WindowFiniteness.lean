import Papers.WP.Proof.Local.BallBorel.ShortTranslations

/-! Fixed-group finiteness requires no uniform primitive bound: the actual
PSL displacement window is the image of a compact SL orbit-map preimage. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set Metric Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation

/-- The exact closed displacement window is compact in actual PSL. -/
theorem isCompact_window (R : ℝ) : IsCompact (window R) := by
  have hSL : IsCompact ((fun a : SL(2, ℝ) => a • UpperHalfPlane.I) ⁻¹'
      Metric.closedBall UpperHalfPlane.I R) :=
    UpperHalfPlane.isProperMap_smul_I.isCompact_preimage (isCompact_closedBall _ _)
  have hq : Continuous (QuotientGroup.mk : SL(2, ℝ) → PSL2) :=
    QuotientGroup.continuous_mk
  have he : (QuotientGroup.mk : SL(2, ℝ) → PSL2) ''
      ((fun a : SL(2, ℝ) => a • UpperHalfPlane.I) ⁻¹'
        Metric.closedBall UpperHalfPlane.I R) = window R := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      change dist UpperHalfPlane.I ((QuotientGroup.mk b : PSL2) • UpperHalfPlane.I) ≤ R
      rw [mk_smul]
      simpa only [mem_preimage, mem_closedBall, dist_comm] using hb
    · intro ha
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective a
      change dist UpperHalfPlane.I ((QuotientGroup.mk b : PSL2) • UpperHalfPlane.I) ≤ R at ha
      rw [mk_smul] at ha
      exact ⟨b, by simpa only [mem_preimage, mem_closedBall, dist_comm] using ha, rfl⟩
  rw [← he]
  exact hSL.image hq

/-- A fixed discrete actual PSL group has only finitely many elements in
each closed displacement window. This is not the paper's UNIFORM bound. -/
theorem finite_group_inter_window (Gamma : Subgroup PSL2) [DiscreteTopology Gamma]
    (R : ℝ) : ((Gamma : Set PSL2) ∩ window R).Finite := by
  have hc : IsCompact ((Gamma : Set PSL2) ∩ window R) :=
    (isCompact_window R).inter_left (Subgroup.isClosed_of_discreteTopology (U := Gamma))
  have hd : DiscreteTopology {a : PSL2 // a ∈ (Gamma : Set PSL2) ∩ window R} :=
    DiscreteTopology.of_subset (s := (Gamma : Set PSL2)) inferInstance Set.inter_subset_left
  exact hc.finite (isDiscrete_iff_discreteTopology.mpr hd)

theorem finite_primitiveWindow (Gamma : Subgroup PSL2) [DiscreteTopology Gamma]
    (R : ℝ) : (primitiveWindow Gamma R).Finite :=
  (finite_group_inter_window Gamma R).subset (fun _ h => ⟨h.1.1, h.2⟩)

end WP.V5.Local.BallBorel
