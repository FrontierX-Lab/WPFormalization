import Papers.WP.Proof.Local.ConformalWitness.RoseCrossing.PlaneRays
import Papers.WP.Proof.Local.ConformalWitness.RootSectors.ActualRoot
import Papers.WP.Proof.Local.ConformalWitness.RoseCurves.OriginalNonseparation

/-! Individually labelled WHOLE ray graphs in the SAME original root disk. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.RoseCrossing

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.V5.Local.ConformalWitness.RootSectors WP.V5.Local.ConformalWitness.RibbonOrder
open WP.Geometry.HyperbolicGaussBonnet

/-- Entire original trace intersection from ALL original cross fibers. This
alone is not yet a transverse chart. -/
theorem original_trace_intersection (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) :
    range (projectedSegment Gamma (a 0)) ∩ range (projectedSegment Gamma (a 1)) =
      {root Gamma} := by
  ext x
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have hh := (circle_cross_fibers_iff Gamma (ha 0) (ha 1)).mp hcross
      (Quot.mk _ s) (Quot.mk _ t) (hs.trans ht.symm)
    exact hs.symm.trans ((congrArg (circleMap Gamma (ha 0)) hh.1).trans
      (circleMap_root Gamma (ha 0)))
  · intro hx
    have he : x = root Gamma := hx
    rw [he]
    exact ⟨⟨0, by simp only [projectedSegment, segment_zero, root]⟩,
      ⟨0, by simp only [projectedSegment, segment_zero, root]⟩⟩

/-- The actual root disk keeps EACH original curve's two signed rays, not
only the union of four rays. The inverse-tail, smallness, all contact fibers
and injectivity at the genuine zero are explicitly used. -/
theorem exists_actual_individual_ray_chart (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a) :
    ∃ (r : ℝ) (hr : 0 < r) (hB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1),
      let F := projection Gamma ∘ diskLift r hB
      IsOpenEmbedding F ∧
        F ⟨0, by simpa only [mem_ball, dist_self] using hr⟩ = root Gamma ∧
        ∀ (z : ball (0 : ℂ) r) (i : Fin 2),
          F z ∈ range (projectedSegment Gamma (a i)) ↔
            ∃ b : Bool, z.val ∈ positiveRay (dartCircle a hAlt (i, b)) := by
  obtain ⟨e, _, r, hr, hB, hF, _, hzero, hgraph, hwhole, hrs⟩ :=
    exists_actual_root_disk Gamma a ha hf hAlt univ isOpen_univ (mem_univ _)
  let L := diskLift r hB
  let F := projection Gamma ∘ L
  have hray (z : ball (0 : ℂ) r) (d : Fin 2 × Bool)
      (hz : z.val ∈ positiveRay (dartCircle a hAlt d)) :
      F z ∈ range (projectedSegment Gamma (a d.1)) := by
    have hzlen : ‖z.val‖ < ‖radialVector (dartElement a d)‖ :=
      (show ‖z.val‖ < r by simpa only [mem_ball, dist_zero_right] using z.property).trans (hrs d)
    have ht : ∃ t : unitInterval, z.val = (t : ℝ) • radialVector (dartElement a d) :=
      (segment_normalized_ray_iff _ (dartVector_ne_zero hAlt d) _ hzlen).mpr hz
    obtain ⟨t, ht⟩ := ht
    have he : segment (dartElement a d) t = L z := by
      apply klein_injective
      exact (klein_segment _ _).trans (ht.symm.trans (hgraph z).2.symm)
    rcases d with ⟨i, b⟩
    cases b
    · exact ⟨t, congrArg (projection Gamma) he⟩
    · have hi : L z ∈ range (segment (a i)⁻¹) := ⟨t, he⟩
      obtain ⟨w, ⟨s, rfl⟩, hw⟩ := (inverse_tail_range (a i)).symm.subset hi
      refine ⟨s, ?_⟩
      exact (projection_smul Gamma ⟨(a i)⁻¹, Gamma.val.group.inv_mem (ha i)⟩ _).symm.trans
        (congrArg (projection Gamma) hw)
  refine ⟨r, hr, hB, hF, hzero, ?_⟩
  intro z i
  constructor
  · intro hi
    obtain ⟨⟨j, b⟩, hj⟩ := (hwhole z).mp (mem_iUnion.mpr ⟨i, hi⟩)
    by_cases hij : i = j
    · subst j
      exact ⟨b, hj⟩
    have hjc := hray z (j, b) hj
    have hzroot : F z = root Gamma := by
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · have hh : F z ∈ range (projectedSegment Gamma (a 0)) ∩
            range (projectedSegment Gamma (a 1)) := ⟨hi, hjc⟩
        rw [original_trace_intersection Gamma a ha hcross] at hh
        exact hh
      · have hh : F z ∈ range (projectedSegment Gamma (a 0)) ∩
            range (projectedSegment Gamma (a 1)) := ⟨hjc, hi⟩
        rw [original_trace_intersection Gamma a ha hcross] at hh
        exact hh
      · exact False.elim (hij rfl)
    have hz0 : z = ⟨0, by simpa only [mem_ball, dist_self] using hr⟩ :=
      hF.injective (hzroot.trans hzero.symm)
    refine ⟨false, 0, le_rfl, ?_⟩
    rw [hz0]
    simp only [zero_smul]
  · rintro ⟨b, hb⟩
    exact hray z (i, b) hb

end WP.V5.Local.ConformalWitness.RoseCrossing
