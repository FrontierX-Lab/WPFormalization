import Papers.WP.Proof.Geometry.ActualCompactConvexGeometricEuler
import Papers.WP.Proof.Geometry.CompactConvexPrimitiveGeometry
import Papers.WP.Proof.Geometry.ActualCompactConvexSingularEuler

/-! The original B interface on the actual compact quotient, with geometric genus and boundary. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric _root_.Topology
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open WP.Topology PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : Set ℍ) (hInv : Invariant Γ C) (hc : IsClosed C)
variable (hconv : GeodesicallyConvex C) (hI : (interior C).Nonempty)
variable (hgeo : LocallyGeodesicBoundary C) (hQ : IsCompact (imageDomain Γ C))

/-- All original fields, with no supplied genus, number of boundaries, homeomorphism or B. -/
def compactBorderedGeometry : BorderedGeometry.{0, 0} where
  surface := compactQuotientSurface Γ C hInv hc hconv hI hgeo hQ
  curves := primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ
  genus := compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ
  cusps := compactCuspCount Γ
  boundaries := compactBoundaryCount Γ C
  euler_negative := by
    rw [compact_cusp_count_zero Γ C hInv hconv hI hQ]
    have hs := compact_geometric_stability Γ C hInv hc hconv hI hgeo hQ
    omega
  negativeEuler := compactNegativeEuler Γ C hInv hc hconv hI hgeo hQ
  euler_eq := compact_negativeEuler_eq Γ C hInv hc hconv hI hgeo hQ
  gauss_bonnet := compact_geometric_gauss_bonnet Γ C hInv hc hconv hI hgeo hQ

@[simp] theorem compactBorderedGeometry_surface :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).surface =
      compactQuotientSurface Γ C hInv hc hconv hI hgeo hQ := rfl

@[simp] theorem compactBorderedGeometry_point :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).surface.Point = Space Γ C := rfl

@[simp] theorem compactBorderedGeometry_domain :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).surface.domain = C := rfl

@[simp] theorem compactBorderedGeometry_project :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).surface.project =
      projection Γ C (basePoint C hI) := rfl

/-- On the physical domain this is the original orbit projection, with the same value. -/
theorem compactBorderedGeometry_project_value (z : ℍ) (hz : z ∈ C) :
    ((compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).surface.project z).val =
      OrbitSurface.projection Γ z :=
  quotientSurface_projection_value Γ C hInv hc hconv hI hgeo
    (area_finite_of_compact_image Γ C hQ) z hz

@[simp] theorem compactBorderedGeometry_area :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).surface.area =
      canonicalArea Γ C := rfl

@[simp] theorem compactBorderedGeometry_curves :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).curves =
      primitiveGeometryOfCompactDomain Γ C hInv hc hconv hI hgeo hQ := rfl

@[simp] theorem compactBorderedGeometry_primitive :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).curves.Primitive =
      Classes.Primitive Γ := rfl

@[simp] theorem compactBorderedGeometry_classOf (u : PrimitiveAxis (DeckGroup Γ) C) :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).curves.classOf u =
      Classes.classOf Γ (forgetAxis Γ C u) := rfl

@[simp] theorem compactBorderedGeometry_axis (c : Classes.Primitive Γ) :
    ((compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).curves.representative c).axis =
      (Classes.representative Γ c).axis := rfl

@[simp] theorem compactBorderedGeometry_length (c : Classes.Primitive Γ) :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).curves.length c =
      Classes.length Γ c := rfl

/-- Traces are the original primitive-class traces, via the actual subtype inclusion. -/
theorem compactBorderedGeometry_trace (c : Classes.Primitive Γ) :
    Subtype.val '' (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).curves.trace c =
      Classes.trace Γ c :=
  compactPrimitiveGeometry_trace Γ C hInv hc hconv hI hgeo hQ c

@[simp] theorem compactBorderedGeometry_short (L : ℝ) :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).curves.short L =
      FreeLoops.localShortClasses Γ (imageDomain Γ C) hQ L := rfl

@[simp] theorem compactBorderedGeometry_genus :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).genus =
      compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ := rfl

/-- The original field is the number of components of this very same physical boundary. -/
@[simp] theorem compactBorderedGeometry_boundaries :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).boundaries =
      Nat.card (ConnectedComponents (boundary Γ C)) := rfl

/-- The original field counts the actual parabolic classes; its vanishing has a proof. -/
@[simp] theorem compactBorderedGeometry_cusps :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).cusps =
      Nat.card (WP.Geometry.HyperbolicCusps.ParabolicCuspClass Γ) := rfl

@[simp] theorem compactBorderedGeometry_cusps_zero :
    (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).cusps = 0 :=
  compact_cusp_count_zero Γ C hInv hconv hI hQ

/-- Its genus has the proved standard-polygon pair representation, not a rank definition. -/
def compactBorderedGeometry_pair :
    StandardOrientable.PairModel (Space Γ C) (boundary Γ C)
      (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).genus
      (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).boundaries :=
  compactStandardPairModel Γ C hInv hc hconv hI hgeo hQ

/-- All standard-polygon pair parameters for the same space and boundary are these fields. -/
theorem compactBorderedGeometry_parameters_unique {g b : ℕ}
    (E : StandardOrientable.PairModel (Space Γ C) (boundary Γ C) g b) :
    g = (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).genus ∧
      b = (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).boundaries :=
  compact_geometric_parameters_unique Γ C hInv hc hconv hI hgeo hQ E

/-- The true original integer singular Euler, expressed by the original B fields. -/
theorem compactBorderedGeometry_singularEuler :
    RationalRelativeDisk.bettiEuler (Space Γ C) =
      (2 : ℤ) - 2 * (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).genus -
        (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).boundaries :=
  compact_geometric_bettiEuler Γ C hInv hc hconv hI hgeo hQ

/-- Compact hyperbolic geometry gives strict, not merely weak, stability. -/
theorem compactBorderedGeometry_stability :
    2 < 2 * (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).genus +
      (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).cusps +
      (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).boundaries := by
  rw [compactBorderedGeometry_cusps_zero]
  change 2 < 2 * compactPolygonGenus Γ C hInv hc hconv hI hgeo hQ +
    0 + compactBoundaryCount Γ C
  simpa only [Nat.add_zero] using compact_geometric_stability Γ C hInv hc hconv hI hgeo hQ

/-- The original interface number is positive and is minus the genuine integer Euler. -/
theorem compactBorderedGeometry_negativeEuler :
    0 < (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).negativeEuler ∧
      ((compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).negativeEuler : ℤ) =
        -RationalRelativeDisk.bettiEuler (Space Γ C) :=
  ⟨compact_negativeEuler_pos Γ C hInv hc hconv hI hgeo hQ,
    compact_negativeEuler_int Γ C hInv hc hconv hI hgeo hQ⟩

/-- The old conditional F consumer now receives the actual constructed B, on the same Q. -/
theorem compactBorderedGeometry_finiteSurfaceCWModel :
    ∃ F : WP.External.ShortSurfaceEulerGeometry.FiniteSurfaceCWModel
        (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ),
      F.Carrier = (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).surface.Point ∧
      HEq F.equivalent (ContinuousMap.HomotopyEquiv.refl
        (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ).surface.Point) :=
  exists_finiteSurfaceCWModel_of_surface_eq Γ C hI.choose hInv hc hconv
    hI.choose_spec hQ hgeo (compactBorderedGeometry Γ C hInv hc hconv hI hgeo hQ) rfl

end WP.Geometry.HyperbolicModel.ConvexDomain
