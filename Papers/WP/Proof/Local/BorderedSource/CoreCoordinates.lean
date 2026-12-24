import Papers.WP.Proof.Local.BorderedWP.AuxiliaryFamily
import Papers.WP.Proof.Local.Joint.CanonicalDeck

/-! A same-literal-core coordinate/area source specification. No instance is
asserted; in particular partial-domain local_area does not exclude extra
boundary mass. Full physical area compatibility is an explicit normal input. -/
noncomputable section
set_option autoImplicit false
universe u
open Set MeasureTheory
open scoped UpperHalfPlane
namespace WP.V5.Local.BorderedSource
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.External.HyperbolicPacking

abbrev CorePoint (Γ : SurfaceGroup) := {p : OrbitSurface Γ // p∈convexCoreRegion Γ}

/-- Literal restriction of the actual Dirichlet area to the actual core. -/
def coreArea (Γ : SurfaceGroup) : Measure (CorePoint Γ) :=
  (area Γ).comap Subtype.val

lemma coreArea_map (Γ : SurfaceGroup) (h : MeasurableSet (convexCoreRegion Γ)) :
    (coreArea Γ).map Subtype.val=(area Γ).restrict (convexCoreRegion Γ) :=
  map_comap_subtype_coe h (area Γ)

/-- A universal geometric source realization. It identifies the actual deck
and lift domain by an orientation-preserving plane coordinate, and identifies
ALL physical area including boundary. There is no primitive/filling/count,
carrier class, symmetry factor, F_s identification or statistical field. -/
structure CoreCoordinateRealization (S : QuotientSurface.{u}) (Γ : SurfaceGroup) where
  geometry : QuotientGeometrySpecification Γ
  core_measurable : MeasurableSet (convexCoreRegion Γ)
  coordinate : PSL2
  group_eq : S.Γ =
    (Γ.val.group.map (MulAut.conj coordinate).toMonoidHom).map pslToIsometryHom
  domain_eq : S.domain = (fun z : ℍ=>coordinate • z) '' CoreCover.coreDomain Γ.val.group
  point : CorePoint Γ ≃ S.Point
  point_isometry : letI := metricSpaceFromSpecification Γ geometry
    Isometry point
  point_projection : ∀ (z : ℍ) (hz : z∈CoreCover.coreDomain Γ.val.group),
    point ⟨projection Γ z,⟨z,hz,rfl⟩⟩=S.project (coordinate • z)
  area_preserving : MeasurePreserving point (coreArea Γ) S.area

/-- The native metric map is derived from the fixed cover's point equivalence
and exact quotient metric. No freely selected metric is introduced. -/
def CoreCoordinateRealization.pointIsometry {S : QuotientSurface.{u}} {Γ : SurfaceGroup}
    (C : CoreCoordinateRealization S Γ) :
    letI := metricSpaceFromSpecification Γ C.geometry
    CorePoint Γ ≃ᵢ S.Point := by
  letI := metricSpaceFromSpecification Γ C.geometry
  exact ⟨C.point,C.point_isometry⟩

/-- Full measure transport follows from the normal full-area source input;
it is not inferred from numeric Gauss--Bonnet or interior local_area. -/
lemma CoreCoordinateRealization.area_map {S : QuotientSurface.{u}} {Γ : SurfaceGroup}
    (C : CoreCoordinateRealization S Γ) : (coreArea Γ).map C.point=S.area :=
  C.area_preserving.map_eq

end WP.V5.Local.BorderedSource
