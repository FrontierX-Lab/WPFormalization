import Papers.WP.Proof.Geometry.ActualThreePatchRelativeDiagram

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.ThreePatchBase
namespace WP.Geometry.GlobalFourMarked
open ProjectiveNodeComponents ThreePatchBase
variable (K : Type) [Field K]

/-- Expose the colimit already supplied by the actual equifibered relative datum. -/
instance conicDiagram_hasColimit : HasColimit (conicDiagram K) :=
  inferInstanceAs (HasColimit (relativeData K).functor)

/-- The genuine colimit of the three original conics along the proved δ transitions. -/
abbrev Total : Scheme.{0} := (relativeData K).glued

def projection : Total K ⟶ projectiveLine K := (relativeData K).toBase

def localInclusion (i : Fin 3) : ProjectiveMarkedSmoothing.Family K ⟶ Total K :=
  colimit.ι (conicDiagram K) (some i)

def commonInclusion : SmoothParameterChanges.Curve K 0 ⟶ Total K :=
  colimit.ι (conicDiagram K) none

/-- The actual parent δij are precisely the overlap identifications in this colimit. -/
@[reassoc] theorem overlap_transition (i j : Fin 3) :
    (ThreePatchTransitions.transition K i j).hom ≫
      Prestable.familyToOriginal K (SmoothParameterChanges.toMarkedBase K j) ≫
        localInclusion K j =
      Prestable.familyToOriginal K (SmoothParameterChanges.toMarkedBase K i) ≫
        localInclusion K i := by
  apply (cancel_epi (ThreePatchTransitions.transition K 0 i).hom).mp
  have hc := congrArg Iso.hom (ThreePatchTransitions.transition_cocycle K 0 i j)
  simp only [Iso.trans_hom] at hc
  rw [← Category.assoc (ThreePatchTransitions.transition K 0 i).hom
    (ThreePatchTransitions.transition K i j).hom, hc]
  have hi := colimit.w (conicDiagram K) (WidePushoutShape.Hom.init i)
  have hj := colimit.w (conicDiagram K) (WidePushoutShape.Hom.init j)
  change conicEmbedding K i ≫ localInclusion K i = commonInclusion K at hi
  change conicEmbedding K j ≫ localInclusion K j = commonInclusion K at hj
  simp only [conicEmbedding, Category.assoc] at hi hj
  exact hj.trans hi.symm

instance localInclusion_open (i : Fin 3) : IsOpenImmersion (localInclusion K i) := by
  change IsOpenImmersion ((relativeData K).cover.f (some i))
  infer_instance

@[reassoc] theorem local_triangle (i : Fin 3) : localInclusion K i ≫ projection K =
    ProjectiveMarkedSmoothing.structureMorphism K ≫ openPatch K i :=
  (relativeData K).ι_toBase (some i)

@[reassoc] theorem common_triangle : commonInclusion K ≫ projection K =
    Prestable.familyProjection K (SmoothParameterChanges.toMarkedBase K 0) ≫ commonToLine K :=
  (relativeData K).ι_toBase none

/-- Whole-scheme Cartesian squares, not only identities on geometric points. -/
theorem local_isPullback (i : Fin 3) : IsPullback
    (ProjectiveMarkedSmoothing.structureMorphism K) (localInclusion K i)
    (openPatch K i) (projection K) :=
  (relativeData K).isPullback_natTrans_ι_toBase (some i)

/-- All three original local conics are exactly the Cartesian local restrictions. -/
def localPullbackIso (i : Fin 3) : ProjectiveMarkedSmoothing.Family K ≅
    pullback (projection K) (openPatch K i) := (local_isPullback K i).flip.isoPullback

@[reassoc] theorem localPullbackIso_total (i : Fin 3) : (localPullbackIso K i).hom ≫
    pullback.fst _ _ = localInclusion K i := (local_isPullback K i).flip.isoPullback_hom_fst

@[reassoc] theorem localPullbackIso_ground (i : Fin 3) : (localPullbackIso K i).hom ≫
    pullback.snd _ _ = ProjectiveMarkedSmoothing.structureMorphism K :=
  (local_isPullback K i).flip.isoPullback_hom_snd

/-- The local-to-global boundary is discharged on the actual whole Cartesian squares. -/
theorem projection_proper : IsProper (projection K) := by
  have := ProjectiveMarkedSmoothing.structureMorphism_proper K
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (ThreePatchBase.openCover K)
  intro i
  change IsProper (pullback.snd (projection K) (openPatch K i))
  rw [← (local_isPullback K i).flip.isoPullback_inv_snd]
  infer_instance

theorem projection_flat : Flat (projection K) := by
  have := ProjectiveMarkedSmoothing.structureMorphism_flat K
  apply IsZariskiLocalAtTarget.of_openCover (P := @Flat) (ThreePatchBase.openCover K)
  intro i
  change Flat (pullback.snd (projection K) (openPatch K i))
  rw [← (local_isPullback K i).flip.isoPullback_inv_snd]
  infer_instance

theorem projection_lfp : LocallyOfFinitePresentation (projection K) := by
  have := ProjectiveMarkedSmoothing.family_locallyOfFinitePresentation K
  apply IsZariskiLocalAtTarget.of_openCover (P := @LocallyOfFinitePresentation)
    (ThreePatchBase.openCover K)
  intro i
  change LocallyOfFinitePresentation (pullback.snd (projection K) (openPatch K i))
  rw [← (local_isPullback K i).flip.isoPullback_inv_snd]
  infer_instance

end WP.Geometry.GlobalFourMarked
