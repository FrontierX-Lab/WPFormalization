import Papers.WP.Proof.Geometry.SourceBorderedClassics.SourceConvexFreeHomotopy
import Papers.WP.Proof.External.ShortBorderedLoopGeometry
import Papers.WP.Proof.Geometry.InvariantConvexDomainAxes

/-! All original straightening fields for the same actual closed convex
bordered quotient and actual primitive catalogue. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.BorderedClassics
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortBorderedLoopGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (l : SL2Lift (sourceDeck B.surface))

local instance sourceStraighteningDeckDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance sourceStraighteningDeckFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

local notation "S" => B.surface
local notation "axisFor" => axisToSL S l
local notation "full" => sourceOrbitLoop S l

private def domainAxis (a : PrimitiveAxis (DeckGroup l.group) univ)
    (h : ∀ t, a.axis t ∈ B.surface.domain) : PrimitiveAxis B.surface.Γ B.surface.domain where
  deck := MulEquiv.subgroupCongr (source_deck_image_eq S l) a.deck
  axis := a.axis
  isometry := a.isometry
  period := a.period
  period_pos := a.period_pos
  translates := a.translates
  in_domain := h
  primitive b m hm hb := by
    apply a.primitive ((MulEquiv.subgroupCongr (source_deck_image_eq S l)).symm b) m hm
    simpa only [map_pow, MulEquiv.symm_apply_apply] using
      congrArg (MulEquiv.subgroupCongr (source_deck_image_eq S l)).symm hb

private theorem axisFor_domainAxis (a : PrimitiveAxis (DeckGroup l.group) univ)
    (h : ∀ t, a.axis t ∈ B.surface.domain) : axisFor (domainAxis B l a h) = a := by
  cases a
  simp only [axisToSL, domainAxis, MulEquiv.symm_apply_apply]

private theorem source_axis_class_eq_iff (a b : PrimitiveAxis B.surface.Γ B.surface.domain) :
    Classes.classOf l.group (axisFor a) = Classes.classOf l.group (axisFor b) ↔
      B.curves.classOf a = B.curves.classOf b := by
  rw [Classes.class_eq_iff, B.curves.class_eq_iff]
  exact conjugateOrInverse_map (MulEquiv.subgroupCongr (source_deck_image_eq S l)).symm _ _

theorem source_primitive_class_eq_iff (γ δ : B.curves.Primitive) :
    Classes.classOf l.group (axisFor (B.curves.representative γ)) =
      Classes.classOf l.group (axisFor (B.curves.representative δ)) ↔ γ = δ := by
  rw [source_axis_class_eq_iff B l, B.curves.class_representative, B.curves.class_representative]

theorem sourceOrbit_imageTrace (γ : B.curves.Primitive) :
    sourceOrbit S l '' B.curves.trace γ =
      OrbitSurface.projection l.group '' range (axisFor (B.curves.representative γ)).axis := by
  rw [PrimitiveGeometry.trace, image_image]
  apply EqOn.image_eq
  rintro _ ⟨t, rfl⟩
  exact sourceOrbit_project S l ((B.curves.representative γ).in_domain t)

include l in
theorem source_border_representative (f : ClosedLoop B.surface.Point)
    (hs : f.Simple) (hp : f.PositiveHomotopyLength) :
    ∃ γ : B.curves.Primitive, (primitiveLoop B γ).UnorientedFreelyHomotopic f := by
  obtain ⟨F, d, hFC, hF, hEnd⟩ := exists_source_deck_lift S l f
  have hd := source_deck_hyperbolic_of_positive S l f hp F hFC hF d hEnd
  have hPrim := FreeLoops.primitive_of_simple_hyperbolic_lift l.group (full f)
    ((sourceOrbitLoop_simple_iff S l f).mpr hs) F (congrFun hF) d hEnd hd
  let a := PrimitiveAxisBridge.primitiveAxis l.group d hd hPrim
  have hDom (t : ℝ) : a.axis t ∈ B.surface.domain := hyperbolicAxis_mem l.group B.surface.domain
    (source_invariant S l) B.surface.domain_closed B.surface.domain_convex B.surface.domain_nonempty d hd t
  let b := domainAxis B l a hDom
  let γ := B.curves.classOf b
  refine ⟨γ, source_unoriented_of_full S l ?_⟩
  rw [sourceOrbit_primitiveLoop B l]
  have heq : Classes.classOf l.group (axisFor (B.curves.representative γ)) =
      Classes.classOf l.group a := by
    rw [← axisFor_domainAxis B l a hDom, source_axis_class_eq_iff B l,
      B.curves.class_representative]
  have hg := (FreeLoops.primitiveLoop_unorientedFreelyHomotopic_iff l.group _ _).mpr heq
  obtain ⟨H⟩ := FreeLoops.freelyHomotopic_primitiveLoop_of_lift l.group (full f) F hF d hEnd hd hPrim
  exact FreeLoops.unorientedFreelyHomotopic_trans_freelyHomotopic _ _ _ hg ⟨H.symm⟩

include l in
/-- All five old fields are on the unchanged original convex source and do
not require the source domain to be all of H². -/
theorem source_borderedLoopStraightening (R : BoundaryRealization B) :
    BorderedLoopStraighteningClassics B R where
  representative := source_border_representative B l
  class_eq γ δ := by
    constructor
    · intro h
      have hh := sourceOrbitLoop_unoriented S l h
      rw [sourceOrbit_primitiveLoop B l, sourceOrbit_primitiveLoop B l] at hh
      exact (source_primitive_class_eq_iff B l γ δ).mp
        ((FreeLoops.primitiveLoop_unorientedFreelyHomotopic_iff l.group _ _).mp hh)
    · rintro rfl
      exact ClosedLoop.unoriented_refl _
  length_minimal γ f h := by
    have hh := sourceOrbitLoop_unoriented S l h
    rw [sourceOrbit_primitiveLoop B l] at hh
    have hm := FreeLoops.primitiveLoop_length_minimal l.group
      (axisFor (B.curves.representative γ)) (full f) hh
    simpa only [sourceOrbitLoop_length, axisToSL, PrimitiveGeometry.length] using hm
  simple_representative γ f hs h := by
    have hh := sourceOrbitLoop_unoriented S l h
    rw [sourceOrbit_primitiveLoop B l] at hh
    have hi := FreeLoops.primitiveAxis_simple_representative l.group
      (axisFor (B.curves.representative γ)) (full f)
      ((sourceOrbitLoop_simple_iff S l f).mpr hs) hh
    intro s hs t ht he
    apply hi hs ht
    change OrbitSurface.projection l.group ((B.curves.representative γ).axis s) =
      OrbitSurface.projection l.group ((B.curves.representative γ).axis t)
    rw [← sourceOrbit_project S l ((B.curves.representative γ).in_domain s),
      ← sourceOrbit_project S l ((B.curves.representative γ).in_domain t)]
    exact congrArg (sourceOrbit S l) he
  disjoint_representatives γ δ f g hs ht hg hh hd := by
    have h1 := sourceOrbitLoop_unoriented S l hg
    have h2 := sourceOrbitLoop_unoriented S l hh
    rw [sourceOrbit_primitiveLoop B l] at h1 h2
    have hd' : Disjoint (full f).trace (full g).trace := by
      have hTrace (L : ClosedLoop B.surface.Point) :
          (full L).trace = sourceOrbit S l '' L.trace := Set.range_comp (sourceOrbit S l) L.map
      rw [hTrace, hTrace]
      exact (Set.disjoint_image_iff (sourceOrbit_isometry S l).injective).mpr hd
    rcases FreeLoops.primitiveAxis_disjoint_representatives l.group
      (axisFor (B.curves.representative γ)) (axisFor (B.curves.representative δ))
      (full f) (full g) ((sourceOrbitLoop_simple_iff S l f).mpr hs)
      ((sourceOrbitLoop_simple_iff S l g).mpr ht) h1 h2 hd' with hEq | hDisj
    · exact Or.inl ((source_primitive_class_eq_iff B l γ δ).mp hEq)
    · right
      rw [← sourceOrbit_imageTrace B l γ, ← sourceOrbit_imageTrace B l δ] at hDisj
      exact (Set.disjoint_image_iff (sourceOrbit_isometry S l).injective).mp hDisj

end WP.V5.Stage1.BorderedClassics
