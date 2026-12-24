import Papers.WP.Proof.Geometry.SourceLoopStraightening.Primitive
import Papers.WP.Proof.Geometry.HyperbolicDisjointRepresentatives

noncomputable section
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.SourceLoops
open Set WP.External.ShortLoopStraighteningGeometry
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Critical.ShortConfiguration

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free B.surface l

local notation "E" => WP.V5.Stage1.CoherentLift.sourceIsometry B.surface hc l
local notation "e" => WP.V5.Stage1.CoherentLift.primitiveEquiv B.surface hc B.curves l

include l

/-- All five original ordinary loop-straightening fields are proved on the
SAME original source. Only the given coherent lift is used. -/
theorem sourceLoopStraightening : LoopStraighteningClassics B hc where
  representative f hs hp := by
    have hs' := (mapLoop_simple_iff (E).symm f).mpr hs
    have hp' := (mapLoop_positiveHomotopyLength_iff (E).symm f).mpr hp
    obtain ⟨c, hcf, _, _⟩ := FreeLoops.exists_primitive_class_of_simple_positive l.group
      (mapLoop (E).symm f) hs' hp'
    let γ := (e).symm c
    let a := WP.V5.Stage1.CoherentLift.axisToSL B.surface l (B.curves.representative γ)
    have hclass : Classes.classOf l.group a =
        Classes.classOf l.group (Classes.representative l.group c) :=
      ((e).apply_symm_apply c).trans (Classes.class_representative l.group c).symm
    have hac := (FreeLoops.primitiveLoop_unorientedFreelyHomotopic_iff l.group a
      (Classes.representative l.group c)).mpr hclass
    refine ⟨γ, ?_⟩
    have h := mapLoop_unoriented E (ClosedLoop.unoriented_trans hac hcf)
    simpa only [a, source_primitiveLoop_eq, mapLoop_mapLoop_symm] using h
  class_eq := source_primitiveLoop_unoriented_iff B hc l
  length_minimal γ f h := by
    have hp := mapLoop_unoriented (E).symm h
    rw [pull_source_primitiveLoop] at hp
    simpa only [mapLoop_length, WP.V5.Stage1.CoherentLift.axisToSL, PrimitiveGeometry.length] using
      FreeLoops.primitiveLoop_length_minimal l.group
        (WP.V5.Stage1.CoherentLift.axisToSL B.surface l (B.curves.representative γ))
        (mapLoop (E).symm f) hp
  simple_representative γ f hs h := by
    have hp := mapLoop_unoriented (E).symm h
    rw [pull_source_primitiveLoop] at hp
    have hs' := (mapLoop_simple_iff (E).symm f).mpr hs
    have hg := FreeLoops.primitiveAxis_simple_representative l.group
      (WP.V5.Stage1.CoherentLift.axisToSL B.surface l (B.curves.representative γ))
      (mapLoop (E).symm f) hs' hp
    intro s hs t ht he
    exact hg hs ht ((E).injective he)
  disjoint_representatives γ δ f g hs ht hγ hδ hd := by
    have hp := mapLoop_unoriented (E).symm hγ
    have hq := mapLoop_unoriented (E).symm hδ
    rw [pull_source_primitiveLoop] at hp hq
    have hs' := (mapLoop_simple_iff (E).symm f).mpr hs
    have ht' := (mapLoop_simple_iff (E).symm g).mpr ht
    have hd' : Disjoint (mapLoop (E).symm f).trace (mapLoop (E).symm g).trace := by
      rw [mapLoop_trace, mapLoop_trace]
      exact (Set.disjoint_image_iff (E).symm.injective).mpr hd
    rcases FreeLoops.primitiveAxis_disjoint_representatives l.group
      (WP.V5.Stage1.CoherentLift.axisToSL B.surface l (B.curves.representative γ))
      (WP.V5.Stage1.CoherentLift.axisToSL B.surface l (B.curves.representative δ))
      (mapLoop (E).symm f) (mapLoop (E).symm g) hs' ht' hp hq hd' with heq | hdisj
    · exact Or.inl ((e).injective heq)
    · right
      change Disjoint (B.surface.project '' Set.range (B.curves.representative γ).axis)
        (B.surface.project '' Set.range (B.curves.representative δ).axis)
      rw [← WP.V5.Stage1.CoherentLift.sourceIsometry_trace B.surface hc l
        (B.curves.representative γ).axis,
        ← WP.V5.Stage1.CoherentLift.sourceIsometry_trace B.surface hc l
        (B.curves.representative δ).axis]
      exact (Set.disjoint_image_iff (E).injective).mpr hdisj

end WP.V5.Stage1.SourceLoops
