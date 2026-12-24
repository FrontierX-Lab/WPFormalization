import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates
import Papers.WP.Proof.Local.CoreCover.CoreHull

/-! The actual mixed cusp/geodesic-boundary marked holonomy slice. This is
not a reweighting or a decoder for an arbitrary old positive-length G fibre.
Its complete quotient may have infinite area; the literal core has finite area.
No classical existence or coordinate instance is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology
open scoped UpperHalfPlane ENNReal
namespace WP.V5.Local.BorderedWP
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.BasedCarrier

/-- The core is fixed by the actual group axes, not supplied as a free domain. -/
def convexCoreRegion (Gamma : SurfaceGroup) : Set (OrbitSurface Gamma) :=
  projection Gamma '' CoreCover.coreDomain Gamma.val.group

def convexCoreArea (Gamma : SurfaceGroup) : ℝ≥0∞ := area Gamma (convexCoreRegion Gamma)

/-- Classical geometric membership in the full actual mixed-end slice.
Positive boundary axes belong to the literal convex-core frontier. All cusps
are exactly zero-labelled peripheral powers. Orientation is fixed by a genuine
plane-homeomorphism marking, independently of metric-only IntrinsicPiece maps.
These are ordinary geometric conditions, with no tuple/orbital bound or law. -/
structure MixedAdmissible {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (L : Fin n → ℝ) (rho : Representation R) : Prop where
  nonnegative : ∀ i, 0 ≤ L i
  faithful : Function.Injective rho.hom
  discrete : DiscreteTopology rho.hom.range
  torsionFree : TorsionFree rho.hom.range
  marking : HasGeometricMarking R rho
  cusps : ∀ b : Deck R.val, IsParabolicPSL (rho.hom b) ↔
    ∃ (i : Fin n) (c : Deck R.val) (m : ℤ), L i = 0 ∧ m ≠ 0 ∧
      b = c * (P.generator i)^m * c⁻¹
  boundary_axial : ∀ i, 0 < L i → IsAxial (rho.hom (P.generator i))
  boundary_length : ∀ i, 0 < L i → physicalLength (rho.hom (P.generator i)) = L i
  boundary_frontier : ∀ i, 0 < L i →
    axisSet (rho.hom (P.generator i)) ⊆ frontier (CoreCover.coreDomain rho.hom.range)
  core_interior_nonempty : (interior (CoreCover.coreDomain rho.hom.range)).Nonempty
  core_finite : convexCoreArea (representationImage R rho discrete torsionFree) ≠ ⊤

abbrev MarkedRepresentation {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (L : Fin n → ℝ) :=
  {rho : Representation R // MixedAdmissible P L rho}

def markedImage {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (rho : MarkedRepresentation P L) : SurfaceGroup :=
  representationImage R rho.val rho.property.discrete rho.property.torsionFree

/-- Exactly the PSL-conjugacy quotient of ALL admissible actual homomorphisms. -/
def MarkedClass {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (L : Fin n → ℝ) :=
  Quot (fun rho sigma : MarkedRepresentation P L => RepresentationConjugate rho.val sigma.val)

instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ) :
    TopologicalSpace (MarkedClass P L) := inferInstanceAs (TopologicalSpace
      (Quot (fun rho sigma : MarkedRepresentation P L => RepresentationConjugate rho.val sigma.val)))
instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ) :
    MeasurableSpace (MarkedClass P L) := borel (MarkedClass P L)
instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ) :
    BorelSpace (MarkedClass P L) := ⟨rfl⟩

def toMarkedClass {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (rho : MarkedRepresentation P L) : MarkedClass P L := Quot.mk _ rho

/-- The full actual orientation-compatible, individually label-preserving
re-marking relation. Boundary components are unparameterized and setwise fixed;
no pointwise-boundary mapping-class group with extra infinite kernel is used. -/
def MarkingOrbit {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (rho sigma : MarkedRepresentation P L) : Prop :=
  ∃ a : MulAut (Deck R.val), GeometricMarkingChange P a ∧
    ∃ h : PSL2, ∀ b : Deck R.val, sigma.val.hom b = h⁻¹*rho.val.hom (a b)*h

/-- Full labelled oriented moduli set, BEFORE its ordinary WP measure is fixed. -/
def Moduli {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (L : Fin n → ℝ) :=
  Quot (fun rho sigma : MarkedRepresentation P L => MarkingOrbit rho sigma)

instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ) :
    TopologicalSpace (Moduli P L) := inferInstanceAs (TopologicalSpace
      (Quot (fun rho sigma : MarkedRepresentation P L => MarkingOrbit rho sigma)))
instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ) :
    MeasurableSpace (Moduli P L) := borel (Moduli P L)
instance {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n) (L : Fin n → ℝ) :
    BorelSpace (Moduli P L) := ⟨rfl⟩

def toModuli {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} (rho : MarkedRepresentation P L) : Moduli P L := Quot.mk _ rho

end WP.V5.Local.BorderedWP
