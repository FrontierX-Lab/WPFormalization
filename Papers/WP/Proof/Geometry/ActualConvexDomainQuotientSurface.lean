import Papers.WP.Proof.Geometry.ActualConvexDomainCanonicalArea

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ)

/-- A genuine interior witness supplies the harmless value of the total map outside its domain. -/
def basePoint (hI : (interior C).Nonempty) : C := ⟨hI.choose, interior_subset hI.choose_spec⟩

/-- The original surface interface on the same actual ambient orbit image and restricted area. -/
def quotientSurface (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hI : (interior C).Nonempty) (hgeo : LocallyGeodesicBoundary C)
    (hfinite : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤) : QuotientSurface where
  Point := Space Γ C
  area := canonicalArea Γ C
  finite_area := by rwa [canonicalArea_univ Γ C hInv hc]
  Γ := DeckGroup Γ
  domain := C
  domain_nonempty := hI.mono interior_subset
  domain_closed := hc
  domain_convex := hconv
  domain_geodesic_boundary := complete_geodesic_boundary C hgeo
  invariant := by
    intro δ z hz
    obtain ⟨γ, rfl⟩ := (deckEquiv Γ).surjective δ
    exact hInv γ z hz
  free := by
    intro δ z he
    obtain ⟨γ, rfl⟩ := (deckEquiv Γ).surjective δ
    have hγ : γ = 1 := IsCancelSMul.eq_one_of_smul he
    rw [hγ, map_one]
  proper_orbit := ActualSurface.finite_bounded_deck_image Γ
  orientation_preserving := by
    intro δ
    obtain ⟨γ, rfl⟩ := (deckEquiv Γ).surjective δ
    exact ⟨γ, deckEquiv_apply Γ γ⟩
  project := projection Γ C (basePoint C hI)
  surjective_on_domain := by
    intro p
    obtain ⟨z, hz, he⟩ := p.property
    refine ⟨z, hz, Subtype.ext ?_⟩
    rw [projection_val_of_mem Γ C (basePoint C hI) z hz]
    exact he
  local_area := local_area Γ C hInv hc (basePoint C hI)
  fibers := by
    intro z hz w hw
    rw [Subtype.ext_iff, projection_val_of_mem Γ C (basePoint C hI) z hz,
      projection_val_of_mem Γ C (basePoint C hI) w hw]
    exact projection_eq_iff_deck Γ z w
  quotient_distance := by
    intro z hz w hw
    exact projection_dist Γ C (basePoint C hI) hz hw

section Identifications
variable (hInv : Invariant Γ C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
variable (hI : (interior C).Nonempty) (hgeo : LocallyGeodesicBoundary C)
variable (hfinite : OrbitSurface.area Γ (imageDomain Γ C) ≠ ⊤)

@[simp] theorem quotientSurface_domain :
    (quotientSurface Γ C hInv hc hconv hI hgeo hfinite).domain = C := rfl

@[simp] theorem quotientSurface_point :
    (quotientSurface Γ C hInv hc hconv hI hgeo hfinite).Point = Space Γ C := rfl

@[simp] theorem quotientSurface_area :
    (quotientSurface Γ C hInv hc hconv hI hgeo hfinite).area = canonicalArea Γ C := rfl

lemma quotientSurface_projection_value (z : ℍ) (hz : z ∈ C) :
    ((quotientSurface Γ C hInv hc hconv hI hgeo hfinite).project z).val =
      OrbitSurface.projection Γ z := projection_val_of_mem Γ C (basePoint C hI) z hz

lemma quotientSurface_boundary_null :
    (quotientSurface Γ C hInv hc hconv hI hgeo hfinite).area (boundary Γ C) = 0 :=
  boundary_area_zero Γ C hInv hc hgeo

end Identifications

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The whole-domain data are ordinary actual geometric facts, not another surface interface. -/
theorem univInvariant : Invariant Γ univ := fun _ _ _ => mem_univ _
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem univGeodesicallyConvex : GeodesicallyConvex univ := fun _ _ _ _ _ _ _ _ => mem_univ _
omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem univInteriorNonempty : (interior (univ : Set ℍ)).Nonempty := by simp

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
theorem univLocallyGeodesicBoundary : LocallyGeodesicBoundary univ := by
  intro z hz
  simp only [frontier_univ, mem_empty_iff_false] at hz

/-- Whole-domain specialization, keeping exactly the area condition used by the old producer. -/
def wholeQuotientSurface (hf : OrbitSurface.area Γ univ ≠ ⊤) : QuotientSurface :=
  quotientSurface Γ univ (univInvariant Γ) isClosed_univ univGeodesicallyConvex
    univInteriorNonempty univLocallyGeodesicBoundary (by rwa [imageDomain_univ])

/-- This real identification, not record equality, compares the two actual carriers and metrics. -/
def wholeIdentification (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    (wholeQuotientSurface Γ hf).Point ≃ᵢ (ActualSurface.quotientSurface Γ hf).Point :=
  univIsometryEquiv Γ

lemma wholeIdentification_project (hf : OrbitSurface.area Γ univ ≠ ⊤) (z : ℍ) :
    wholeIdentification Γ hf ((wholeQuotientSurface Γ hf).project z) =
      (ActualSurface.quotientSurface Γ hf).project z :=
  univ_projection Γ (basePoint univ univInteriorNonempty) z

lemma wholeIdentification_area (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    (wholeQuotientSurface Γ hf).area.map (wholeIdentification Γ hf) =
      (ActualSurface.quotientSurface Γ hf).area := univ_area_map Γ

end WP.Geometry.HyperbolicModel.ConvexDomain
