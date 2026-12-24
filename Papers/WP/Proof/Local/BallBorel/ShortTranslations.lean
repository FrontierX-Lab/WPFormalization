import Papers.WP.Proof.Local.BallBorel.PrimitiveInputs
import Papers.WP.Proof.Local.Representation.QuotientArea

/-! The deterministic metric comparison uses the actual PSL action and the
existing literal infimum-over-orbit distance. Short-window agreement is a
hypothesis of this local comparison lemma, not an input to the full target. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open Set Metric
open scoped UpperHalfPlane MatrixGroups NNReal
namespace WP.V5.Local.BallBorel
open WP.V5.Local WP.V5.Local.Representation

/-- A translation which can improve a distance between two cover `r`-ball
points has root displacement at most `4r`. -/
theorem displacement_le_four_mul_of_short_pair (a : PSL2) (r : ℝ)
    (z w : ℍ) (hz : dist UpperHalfPlane.I z ≤ r)
    (hw : dist UpperHalfPlane.I w ≤ r) (ha : dist z (a • w) ≤ 2 * r) :
    displacement a ≤ 4 * r := by
  have h1 := dist_triangle UpperHalfPlane.I z (a • UpperHalfPlane.I)
  have h2 := dist_triangle z (a • w) (a • UpperHalfPlane.I)
  have h3 : dist (a • w) (a • UpperHalfPlane.I) ≤ r := by
    rw [dist_smul, dist_comm]
    exact hw
  change dist UpperHalfPlane.I (a • UpperHalfPlane.I) ≤ 4 * r
  linarith

/-- The orbit of a smaller actual deck group is a subset of the larger orbit. -/
theorem orbit_subset_of_group_le (H Gamma : SurfaceGroup)
    (hHG : H.val.group ≤ Gamma.val.group) (w : ℍ) :
    MulAction.orbit (Deck H) w ⊆ MulAction.orbit (Deck Gamma) w := by
  intro y hy
  obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hy
  exact MulAction.mem_orbit_iff.mpr ⟨⟨a.val, hHG a.property⟩, rfl⟩

theorem orbitDistance_le_cover_distance (Gamma : SurfaceGroup) (z w : ℍ) :
    orbitDistance Gamma z w ≤ dist z w :=
  infDist_le_dist_of_mem (MulAction.mem_orbit_self w)

/-- If the actual deck groups agree up to displacement `4r`, their restricted
ambient quotient distances agree on cover `r`-ball representatives. -/
theorem orbitDistance_eq_of_short_translations (H Gamma : SurfaceGroup)
    (hHG : H.val.group ≤ Gamma.val.group) (r : ℝ)
    (hshort : ∀ a ∈ Gamma.val.group, displacement a ≤ 4 * r → a ∈ H.val.group)
    (z w : ℍ) (hz : dist UpperHalfPlane.I z ≤ r)
    (hw : dist UpperHalfPlane.I w ≤ r) :
    orbitDistance H z w = orbitDistance Gamma z w := by
  have hneH : (MulAction.orbit (Deck H) w).Nonempty :=
    ⟨w, MulAction.mem_orbit_self w⟩
  have hneG : (MulAction.orbit (Deck Gamma) w).Nonempty :=
    ⟨w, MulAction.mem_orbit_self w⟩
  apply le_antisymm
  · apply (le_infDist hneG).mpr
    intro y hy
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp hy
    by_cases ha : dist z (a • w) ≤ 2 * r
    · have hmem := hshort a.val a.property
        (displacement_le_four_mul_of_short_pair a.val r z w hz hw ha)
      exact infDist_le_dist_of_mem (MulAction.mem_orbit_iff.mpr
        ⟨(⟨a.val, hmem⟩ : Deck H), rfl⟩)
    · have hzw : dist z w ≤ 2 * r := by
        have htri := dist_triangle z UpperHalfPlane.I w
        rw [dist_comm z UpperHalfPlane.I] at htri
        linarith
      exact (orbitDistance_le_cover_distance H z w).trans (hzw.trans (le_of_not_ge ha))
  · exact infDist_le_infDist_of_subset (orbit_subset_of_group_le H Gamma hHG w) hneH

end WP.V5.Local.BallBorel
