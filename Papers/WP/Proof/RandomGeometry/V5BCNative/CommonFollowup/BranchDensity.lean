import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.ComponentDensity

/-! Pointwise root disintegration on the actual context cells. These are
representation computations, not new assumptions about a prefix distribution. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common.Followup
open MeasureTheory Set
open scoped ENNReal

open Classical in
/-- The finite sibling is LEFT and the spine is RIGHT. Every root angle,
complete sibling cell and terminal-prefix coordinate is retained. -/
theorem right_prefix_density (θ : SpineType) (s : Shape)
    (c : WP.V5.BC.PrefixContext Unit)
    (p : WP.V5.BC.Coordinates ((WP.V5.BC.PrefixContext.right () s c).plug .nil)) :
    WP.V5.BC.infinitePrefixDensity θ.val (.right () s c) p =
      let q := WP.V5.BC.splitBranch s (c.plug .nil) p
      ENNReal.ofReal (orientedSplitDensity θ.val q.1.1 q.1.2) * sideCellWeight q.1.1 s *
        (if WP.V5.BC.Admissible q.1.1 s q.2.1 then
          WP.V5.BC.infinitePrefixDensity q.1.2 c q.2.2 else 0) := by
  classical
  change WP.V5.BC.Coordinates (.node () s (c.plug .nil)) at p
  let q := WP.V5.BC.splitBranch s (c.plug .nil) p
  change WP.V5.BC.infinitePrefixDensity θ.val (.right () s c) p =
    ENNReal.ofReal (orientedSplitDensity θ.val q.1.1 q.1.2) * sideCellWeight q.1.1 s *
      (if WP.V5.BC.Admissible q.1.1 s q.2.1 then
        WP.V5.BC.infinitePrefixDensity q.1.2 c q.2.2 else 0)
  have heq : WP.V5.BC.Admissible θ.val (.node () s (c.plug .nil)) p ↔
      θ.val < q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 < Real.pi ∧
      WP.V5.BC.Admissible q.1.1 s q.2.1 ∧
      WP.V5.BC.Admissible q.1.2 (c.plug .nil) q.2.2 := by
    rw [WP.V5.BC.admissible_branch_iff]
    change (0 ≤ θ.val ∧ θ.val < Real.pi ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
    exact ⟨fun h => h.2.2, fun h => ⟨θ.property.1, θ.property.2, h⟩⟩
  by_cases hs : WP.V5.BC.Admissible q.1.1 s q.2.1
  · by_cases ht : WP.V5.BC.Admissible q.1.2 (c.plug .nil) q.2.2
    · by_cases hsum : θ.val < q.1.1 + q.1.2 ∧ q.1.1 + q.1.2 < Real.pi
      · have hp := heq.mpr ⟨hsum.1, hsum.2, hs, ht⟩
        have ha := WP.V5.BC.admissible_type_bounds _ _ _ hs
        have hb := WP.V5.BC.admissible_type_bounds _ _ _ ht
        simp only [WP.V5.BC.infinitePrefixDensity, WP.V5.BC.PrefixContext.plug, ite_eq_left hp, ite_eq_left hs,
          ite_eq_left ht]
        trans ENNReal.ofReal (WP.V5.BC.localSpineProduct θ.val (.right () s c) p)
        · exact ite_eq_left hp
        change ENNReal.ofReal ((WP.V5.BC.criticalF q.1.1 * WP.V5.BC.criticalH q.1.2 /
            WP.V5.BC.criticalH θ.val) * (WP.V5.BC.criticalXi ^ s.numLeaves /
            WP.V5.BC.criticalF q.1.1) * WP.V5.BC.localSpineProduct q.1.2 c q.2.2) = _
        simp only [legacy_F, legacy_H, legacy_xi, sideCellWeight]
        exact oriented_density_product θ q.1.1 q.1.2 ha hb hsum.1 hsum.2 _ _
      · have hp : ¬ WP.V5.BC.Admissible θ.val (.node () s (c.plug .nil)) p :=
          fun hp => hsum ⟨(heq.mp hp).1, (heq.mp hp).2.1⟩
        have hd : ¬ (0 ≤ q.1.1 ∧ 0 ≤ q.1.2 ∧ θ.val < q.1.1 + q.1.2 ∧
            q.1.1 + q.1.2 < Real.pi) := fun h => hsum ⟨h.2.2.1, h.2.2.2⟩
        simp only [WP.V5.BC.infinitePrefixDensity, WP.V5.BC.PrefixContext.plug, ite_eq_right hp,
          orientedSplitDensity, ite_eq_right hd, ENNReal.ofReal_zero, zero_mul]
        exact ite_eq_right hp
    · have hp : ¬ WP.V5.BC.Admissible θ.val (.node () s (c.plug .nil)) p :=
        fun hp => ht (heq.mp hp).2.2.2
      simp only [WP.V5.BC.infinitePrefixDensity, WP.V5.BC.PrefixContext.plug, ite_eq_right hp, ite_eq_right ht,
        ite_eq_left hs, mul_zero]
      exact ite_eq_right hp
  · have hp : ¬ WP.V5.BC.Admissible θ.val (.node () s (c.plug .nil)) p :=
      fun hp => hs (heq.mp hp).2.2.1
    simp only [WP.V5.BC.infinitePrefixDensity, WP.V5.BC.PrefixContext.plug, ite_eq_right hp, ite_eq_right hs, mul_zero]
    exact ite_eq_right hp


open Classical in
/-- The finite sibling is RIGHT and the spine is LEFT. Every root angle,
complete sibling cell and terminal-prefix coordinate is retained. -/
theorem left_prefix_density (θ : SpineType) (s : Shape)
    (c : WP.V5.BC.PrefixContext Unit)
    (p : WP.V5.BC.Coordinates ((WP.V5.BC.PrefixContext.left () s c).plug .nil)) :
    WP.V5.BC.infinitePrefixDensity θ.val (.left () s c) p =
      let q := WP.V5.BC.splitBranch (c.plug .nil) s p
      ENNReal.ofReal (orientedSplitDensity θ.val q.1.2 q.1.1) * sideCellWeight q.1.2 s *
        (if WP.V5.BC.Admissible q.1.2 s q.2.2 then
          WP.V5.BC.infinitePrefixDensity q.1.1 c q.2.1 else 0) := by
  classical
  change WP.V5.BC.Coordinates (.node () (c.plug .nil) s) at p
  let q := WP.V5.BC.splitBranch (c.plug .nil) s p
  change WP.V5.BC.infinitePrefixDensity θ.val (.left () s c) p =
    ENNReal.ofReal (orientedSplitDensity θ.val q.1.2 q.1.1) * sideCellWeight q.1.2 s *
      (if WP.V5.BC.Admissible q.1.2 s q.2.2 then
        WP.V5.BC.infinitePrefixDensity q.1.1 c q.2.1 else 0)
  have heq : WP.V5.BC.Admissible θ.val (.node () (c.plug .nil) s) p ↔
      θ.val < q.1.2 + q.1.1 ∧ q.1.2 + q.1.1 < Real.pi ∧
      WP.V5.BC.Admissible q.1.2 s q.2.2 ∧
      WP.V5.BC.Admissible q.1.1 (c.plug .nil) q.2.1 := by
    rw [WP.V5.BC.admissible_branch_iff]
    change (0 ≤ θ.val ∧ θ.val < Real.pi ∧ _ ∧ _ ∧ _ ∧ _) ↔ _
    constructor
    · rintro ⟨h0, hπ, hs0, hsπ, hcont, hside⟩
      exact ⟨by simpa only [add_comm] using hs0,
        by simpa only [add_comm] using hsπ, hside, hcont⟩
    · rintro ⟨hs0, hsπ, hside, hcont⟩
      exact ⟨θ.property.1, θ.property.2, by simpa only [add_comm] using hs0,
        by simpa only [add_comm] using hsπ, hcont, hside⟩
  by_cases hs : WP.V5.BC.Admissible q.1.2 s q.2.2
  · by_cases ht : WP.V5.BC.Admissible q.1.1 (c.plug .nil) q.2.1
    · by_cases hsum : θ.val < q.1.2 + q.1.1 ∧ q.1.2 + q.1.1 < Real.pi
      · have hp := heq.mpr ⟨hsum.1, hsum.2, hs, ht⟩
        have ha := WP.V5.BC.admissible_type_bounds _ _ _ hs
        have hb := WP.V5.BC.admissible_type_bounds _ _ _ ht
        simp only [WP.V5.BC.infinitePrefixDensity, WP.V5.BC.PrefixContext.plug, ite_eq_left hp, ite_eq_left hs,
          ite_eq_left ht]
        trans ENNReal.ofReal (WP.V5.BC.localSpineProduct θ.val (.left () s c) p)
        · exact ite_eq_left hp
        change ENNReal.ofReal ((WP.V5.BC.criticalF q.1.2 * WP.V5.BC.criticalH q.1.1 /
            WP.V5.BC.criticalH θ.val) * (WP.V5.BC.criticalXi ^ s.numLeaves /
            WP.V5.BC.criticalF q.1.2) * WP.V5.BC.localSpineProduct q.1.1 c q.2.1) = _
        simp only [legacy_F, legacy_H, legacy_xi, sideCellWeight]
        exact oriented_density_product θ q.1.2 q.1.1 ha hb hsum.1 hsum.2 _ _
      · have hp : ¬ WP.V5.BC.Admissible θ.val (.node () (c.plug .nil) s) p :=
          fun hp => hsum ⟨(heq.mp hp).1, (heq.mp hp).2.1⟩
        have hd : ¬ (0 ≤ q.1.2 ∧ 0 ≤ q.1.1 ∧ θ.val < q.1.2 + q.1.1 ∧
            q.1.2 + q.1.1 < Real.pi) := fun h => hsum ⟨h.2.2.1, h.2.2.2⟩
        simp only [WP.V5.BC.infinitePrefixDensity, WP.V5.BC.PrefixContext.plug, ite_eq_right hp,
          orientedSplitDensity, ite_eq_right hd, ENNReal.ofReal_zero, zero_mul]
        exact ite_eq_right hp
    · have hp : ¬ WP.V5.BC.Admissible θ.val (.node () (c.plug .nil) s) p :=
        fun hp => ht (heq.mp hp).2.2.2
      simp only [WP.V5.BC.infinitePrefixDensity, WP.V5.BC.PrefixContext.plug, ite_eq_right hp, ite_eq_right ht,
        ite_eq_left hs, mul_zero]
      exact ite_eq_right hp
  · have hp : ¬ WP.V5.BC.Admissible θ.val (.node () (c.plug .nil) s) p :=
      fun hp => hs (heq.mp hp).2.2.1
    simp only [WP.V5.BC.infinitePrefixDensity, WP.V5.BC.PrefixContext.plug, ite_eq_right hp, ite_eq_right hs, mul_zero]
    exact ite_eq_right hp

end WP.V5.Brownian.BC.Common.Followup
