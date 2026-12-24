import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopAffine
import Papers.WP.Proof.AlgebraicGeometry.ActualStableFibreComponentCount

/-! The two marked sections lie together in a smooth affine chart of the original field curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable [IsAlgClosed K] (F : StableMarkedCurveFamily (Spec (CommRingCat.of K)) g n)

private abbrev X₀ := F.prestable.curve
private abbrev q := F.prestable.projection
private abbrev a := F.prestable.marks

omit [IsAlgClosed K] in
theorem closed (i : Fin n) : IsClosed ({a F i o} : Set (X₀ F)) := by
  let _ := F.prestable.proper
  let : IsClosedImmersion (a F i) :=
    isClosedImmersion_of_comp_eq_id (q F) _ (F.prestable.section_eq i)
  have he : Set.range (a F i) = {a F i o} := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact congrArg (a F i) (Subsingleton.elim z o)
    rintro rfl
    exact Set.mem_range_self _
  rw [← he]
  exact (a F i).isClosedEmbedding.isClosed_range

omit [IsAlgClosed K] in
theorem smooth_mark (i : Fin n) :
    letI := F.prestable.lfp
    a F i o ∈ (q F).smoothLocus := by
  let _ := F.prestable.lfp
  let D := F.prestable.smoothMarks i
  let _ := D.open_j
  let _ := D.smooth
  change F.prestable.marks i o ∈ F.prestable.projection.smoothLocus
  rw [← D.factor,Scheme.Hom.comp_apply]
  change D.sectionLift o ∈ D.j ⁻¹ᵁ F.prestable.projection.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  trivial

theorem mark_chart (i j : Fin n) :
    ∃ (U : (X₀ F).Opens) (hU : IsAffineOpen U),
      SmoothOfRelativeDimension 1 (hU.fromSpec ≫ q F) ∧ a F i o ∈ U ∧ a F j o ∈ U := by
  let _ := F.prestable.proper
  let _ := F.prestable.lfp
  let P := BoundedPole.field_fibre F
  let : IsReduced (X₀ F) := atWorstNodal_isReduced _ P.nodal
  let : IsLocallyNoetherian (X₀ F) := LocallyOfFiniteType.isLocallyNoetherian (q F)
  let : CompactSpace (X₀ F) := QuasiCompact.compactSpace_of_compactSpace (q F)
  let : IsNoetherian (X₀ F) := ⟨⟩
  obtain ⟨U,hU,hs,hi,hj⟩ := neighbourhood (q F) P (closed F i) (closed F j)
    (smooth_mark F i) (smooth_mark F j)
  let : Smooth (hU.fromSpec ≫ q F) := by
    apply Scheme.Hom.smoothLocus_eq_top_iff.mp
    rw [← Scheme.Hom.preimage_smoothLocus_eq]
    apply top_unique
    intro y _
    exact hs (hU.range_fromSpec.le (Set.mem_range_self y))
  exact ⟨U,hU,RationalGluing.smooth_open_dimension F hU.fromSpec,hi,hj⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
