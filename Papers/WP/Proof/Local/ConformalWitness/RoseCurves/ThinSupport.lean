import Papers.WP.Proof.Local.ConformalWitness.ChordGerms.ChordTransport
import Papers.WP.Proof.Local.ConformalWitness.OpenOneFace.ActualOneFace
import Papers.WP.Proof.Local.ConformalWitness.NonseparatingCurves.AmbientTransport
import Papers.WP.Proof.Geometry.ClosedConvexGeodesicDomainBoundary
import Mathlib.MeasureTheory.Measure.OpenPos

/-! Genuine thinness of the SAME two original projected Klein chords. -/

noncomputable section
open Set Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.RoseCurves

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicDirichlet

/-- The actual original chord is contained in an actual normalized geodesic
line. Degenerate endpoints are allowed. -/
theorem chord_volume_zero (p q : ℍ) : volume (range (kleinSegment p q)) = 0 := by
  obtain ⟨P, _, _, hP⟩ := exists_chord_frame p q
  exact measure_mono_null (by rintro z ⟨t, rfl⟩; exact hP t)
    (volume_conjugateAxis P)

/-- ALL upstairs lifts of the original projected chord form a countable union
of actual translated null chords, not a claimed null quotient measure. -/
theorem projected_chord_preimage_volume_zero (Gamma : SurfaceGroup) (a : PSL2) :
    volume (projection Gamma ⁻¹' range (projectedSegment Gamma a)) = 0 := by
  have hsub : projection Gamma ⁻¹' range (projectedSegment Gamma a) ⊆
      ⋃ g : Deck Gamma, range (kleinSegment (g.val • UpperHalfPlane.I)
        (g.val • (a • UpperHalfPlane.I))) := by
    rintro z ⟨t, ht⟩
    obtain ⟨g, hg⟩ := (projection_eq_iff Gamma _ _).mp ht
    apply mem_iUnion.mpr
    refine ⟨g, ?_⟩
    have hz : z ∈ (fun w : ℍ => g.val • w) '' range (BasedLoops.segment a) :=
      ⟨_, ⟨t, rfl⟩, hg⟩
    change z ∈ (fun w : ℍ => g.val • w) '' range
      (kleinSegment UpperHalfPlane.I (a • UpperHalfPlane.I)) at hz
    rw [chord_image_smul] at hz
    exact hz
  exact measure_mono_null hsub
    ((measure_iUnion_null_iff).mpr (fun g => chord_volume_zero _ _))

/-- The SAME original two-loop support has empty ambient interior. Only true
upstairs volume, effective deck fibers and nonempty-open positivity are used. -/
theorem original_support_interior_empty (Gamma : SurfaceGroup) (a : Fin 2 → PSL2) :
    interior (⋃ i : Fin 2, range (projectedSegment Gamma (a i))) = ∅ := by
  have hn : volume (projection Gamma ⁻¹' (⋃ i : Fin 2,
      range (projectedSegment Gamma (a i)))) = 0 := by
    rw [preimage_iUnion]
    exact measure_iUnion_null_iff.mpr (fun i => projected_chord_preimage_volume_zero Gamma (a i))
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨z, rfl⟩ := projection_surjective Gamma p
  have ho : IsOpen (projection Gamma ⁻¹' interior (⋃ i : Fin 2,
      range (projectedSegment Gamma (a i)))) :=
    isOpen_interior.preimage (continuous_projection Gamma)
  have hz : 0 < volume (projection Gamma ⁻¹' interior (⋃ i : Fin 2,
      range (projectedSegment Gamma (a i)))) := ho.measure_pos volume ⟨z, hp⟩
  exact (ne_of_gt hz) (measure_mono_null (preimage_mono interior_subset) hn)

end WP.V5.Local.ConformalWitness.RoseCurves
