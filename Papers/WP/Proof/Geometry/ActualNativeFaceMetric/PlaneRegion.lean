import Papers.WP.Proof.Geometry.ActualNativeFaceMetric.NativeOrbit

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NativeFaceMetric
open Set MeasureTheory _root_.Topology
open WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface)) (s : Finset B.curves.Primitive)
  (z : ℍ) (hz : B.surface.project z ∈ carrier B s)
  (N : EmbeddedNetwork.{u,0} B.surface.Point) [PreconnectedSpace N.support]
  (hN : N.support = carrier B s) (hNon : 2 ≤ s.card ∨ ∃ γ ∈ s, ¬SimpleTrace B γ)
local notation "Q" => CoreAmbientCut.actualCorePiece B hc l s z hz N hN hNon
local notation "F" => CorePI1.actualBoundaryCut B hc l s z hz N hN hNon
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local notation "J" => CorePI1.actualFullOrbitMap B hc l s z hz N hN hNon
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

/-- A plane region in the SAME partial native core has a genuine geometric
lift. Its original projection is a section ON THE TRUE domain, its image
is open and lies in the true interior, and the SAME physical area and local
metric agree. A mere topological plane model does not supply these facts:
they are proved using the full K covering, planar IOD and exact native data. -/
theorem actual_planar_native_region_metric_lift
    (A : Set (Q).model.surface.Point) (e : A ≃ₜ ℂ) :
    ∃ L : C(A,ℍ), IsOpenEmbedding L ∧
      (∀ p, OrbitSurface.projection K (L p) = J p.val) ∧
      (∀ p, (Q).model.surface.project (L p) = p.val) ∧
      range L ⊆ interior (Q).model.surface.domain ∧
      A ⊆ intrinsicInterior (Q).model ∧
      IsOpen A ∧
      (Q).model.surface.area A = volume (range L) ∧
      (∀ p, ∃ V : Set A, IsOpen V ∧ p ∈ V ∧
        ∀ q ∈ V, ∀ r ∈ V,
          dist (L q) (L r) = dist (q.val : (Q).model.surface.Point) r.val) := by
  let i : A → OrbitSurface K := fun p => J p.val
  have hi : Isometry i := (actual_full_orbit_isometry B hc l s z hz N hN hNon).comp
    isometry_subtype_coe
  obtain ⟨L,hLo,hLi,hArea,hMetric⟩ := planar_isometric_cover_section K e i hi
  have hLC : range L ⊆ C := by
    rintro w ⟨p,rfl⟩
    have hp : L p ∈ OrbitSurface.projection K ⁻¹' imageDomain K C := by
      change OrbitSurface.projection K (L p) ∈ imageDomain K C
      rw [hLi p]
      exact actual_full_orbit_mem_domain B hc l s z hz N hN hNon p.val
    rwa [preimage_imageDomain K C (FiniteCut.pieceDomain_invariant l.group F z)] at hp
  have hLI : range L ⊆ interior C := interior_maximal hLC hLo.isOpen_range
  have hLnative : range L ⊆ interior (Q).model.surface.domain := by
    rw [actual_native_domain B hc l s z hz N hN hNon]
    exact hLI
  have hSect (p : A) : (Q).model.surface.project (L p) = p.val := by
    apply (actual_full_orbit_isometry B hc l s z hz N hN hNon).injective
    rw [CorePI1.actualFullOrbitMap_project B hc l s z hz N hN hNon (L p)
      (interior_subset (hLnative (mem_range_self p)))]
    exact hLi p
  have hr : range i = J '' A := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨p.val,p.property,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨⟨p,hp⟩,rfl⟩
  have hIm : J '' A = OrbitSurface.projection K '' range L := by
    rw [←hr,←Set.range_comp]
    exact (congrArg Set.range (funext hLi)).symm
  have hOpen : IsOpen A := by
    have hOI : IsOpen (J '' A) := by
      rw [hIm]
      exact (OrbitSurface.isOpenQuotientMap_projection K).isOpenMap _ hLo.isOpen_range
    have he : J ⁻¹' (J '' A) = A := preimage_image_eq _
      (actual_full_orbit_isometry B hc l s z hz N hN hNon).injective
    exact he ▸ hOI.preimage (J).continuous
  have hInt : A ⊆ intrinsicInterior (Q).model := by
    intro p hp
    let q : A := ⟨p,hp⟩
    exact ⟨L q,hLnative (mem_range_self q),hSect q⟩
  refine ⟨L,hLo,hLi,hSect,hLnative,hInt,hOpen,?_,hMetric⟩
  rw [actual_native_area_eq_orbit_image B hc l s z hz N hN hNon,←hr]
  exact hArea

end WP.V5.Stage1.NativeFaceMetric
