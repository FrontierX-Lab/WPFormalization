import Papers.WP.Proof.Local.WeilPetersson.PeripheralData
import Papers.WP.Proof.Local.Representation.FrameRooting
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.UnitInterval

/-! Actual reference-deck representations, equivariant marking lifts and
geometric re-marking relations. No arbitrary decoder, selected representation
family, mapping-class action, FN chart, or WP measure is supplied as a field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open scoped UpperHalfPlane MatrixGroups
open Set Topology
namespace WP.V5.Local.FN
open WP.V5.Local WP.V5.Local.Representation

abbrev IsotopyTime := Icc (0 : ℝ) 1

/-- An actual isotopy through homeomorphisms of the plane. A mere homotopy
of maps would also admit orientation reversal because ℍ is contractible. Both
the homeomorphisms and their inverses must vary jointly continuously. -/
def IsotopicToIdentity (f : ℍ ≃ₜ ℍ) : Prop :=
  ∃ H : IsotopyTime → (ℍ ≃ₜ ℍ),
    H ⟨0, by norm_num⟩ = Homeomorph.refl ℍ ∧ H ⟨1, by norm_num⟩ = f ∧
    Continuous (fun p : IsotopyTime × ℍ => H p.1 p.2) ∧
    Continuous (fun p : IsotopyTime × ℍ => (H p.1).symm p.2)

theorem isotopicToIdentity_refl : IsotopicToIdentity (Homeomorph.refl ℍ) :=
  ⟨fun _ => Homeomorph.refl ℍ, rfl, rfl, continuous_snd, continuous_snd⟩

/-- Exactly all homomorphisms from the actual reference deck group, not a
set of independently selected surface representatives. -/
structure Representation (R : CofiniteSurfaceGroup) where
  hom : Deck R.val →* PSL2

instance representationTopology (R : CofiniteSurfaceGroup) : TopologicalSpace (Representation R) :=
  TopologicalSpace.induced (fun rho : Representation R => (rho.hom : Deck R.val → PSL2)) inferInstance

instance representationMeasurable (R : CofiniteSurfaceGroup) : MeasurableSpace (Representation R) :=
  borel (Representation R)

instance representationBorel (R : CofiniteSurfaceGroup) : BorelSpace (Representation R) := ⟨rfl⟩

/-- The fixed image subgroup, with ordinary discrete/torsion-free proofs. -/
@[reducible] def representationImage (R : CofiniteSurfaceGroup) (rho : Representation R)
    (hd : DiscreteTopology rho.hom.range) (ht : WP.V5.Local.TorsionFree rho.hom.range) :
    SurfaceGroup := by
  letI := hd
  let C : ClosedSubgroup PSL2 :=
    { toSubgroup := rho.hom.range
      isClosed' := Subgroup.isClosed_of_discreteTopology }
  exact ⟨⟨C⟩, hd, ht⟩

/-- A true orientation-compatible marking lift from the reference surface.
The marking is equivariant for the ACTUAL reference and represented actions. -/
def HasGeometricMarking (R : CofiniteSurfaceGroup) (rho : Representation R) : Prop :=
  ∃ f : ℍ ≃ₜ ℍ, IsotopicToIdentity f ∧
    ∀ (a : Deck R.val) (z : ℍ), f ((a : PSL2) • z) = rho.hom a • f z

/-- Ordinary finite-area type-preserving marked Fuchsian conditions. Every
condition concerns the fixed homomorphism/image and actual parabolics. No FN
coordinate, decoder, or stochastic/statistical conclusion is a field. -/
structure Admissible {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (rho : Representation R) : Prop where
  faithful : Function.Injective rho.hom
  discrete : DiscreteTopology rho.hom.range
  torsionFree : WP.V5.Local.TorsionFree rho.hom.range
  cofinite : IsCofinite (representationImage R rho discrete torsionFree)
  typePreserving : ∀ a : Deck R.val, IsParabolicPSL (rho.hom a) ↔ IsParabolicPSL (a : PSL2)
  marking : HasGeometricMarking R rho

abbrev MarkedRepresentation {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) := {rho : Representation R // Admissible P rho}

def markedImage {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (rho : MarkedRepresentation P) : SurfaceGroup :=
  representationImage R rho.val rho.property.discrete rho.property.torsionFree

/-- Postcomposition by actual orientation-preserving hyperbolic isometries. -/
def RepresentationConjugate {R : CofiniteSurfaceGroup}
    (rho sigma : Representation R) : Prop :=
  ∃ h : PSL2, ∀ a : Deck R.val, sigma.hom a = h⁻¹ * rho.hom a * h

def MarkedClass {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) :=
  Quot (fun rho sigma : MarkedRepresentation P => RepresentationConjugate rho.val sigma.val)

instance markedClassTopology {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) : TopologicalSpace (MarkedClass P) :=
  inferInstanceAs (TopologicalSpace
    (Quot (fun rho sigma : MarkedRepresentation P => RepresentationConjugate rho.val sigma.val)))

instance markedClassMeasurable {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) : MeasurableSpace (MarkedClass P) := borel (MarkedClass P)

instance markedClassBorel {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) : BorelSpace (MarkedClass P) := ⟨rfl⟩

/-- Actual automorphisms realized by orientation-compatible reference
homeomorphism lifts and preserving each peripheral label. This predicate is
not an arbitrary automorphism subgroup renamed as a mapping-class group. -/
def GeometricMarkingChange {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (a : MulAut (Deck R.val)) : Prop :=
  PreservesPeripheralLabels P a ∧
    ∃ f : ℍ ≃ₜ ℍ, IsotopicToIdentity f ∧
      ∀ (b : Deck R.val) (z : ℍ), f ((b : PSL2) • z) = (a b : PSL2) • f z

/-- The complete re-marking relation quantifies ALL such geometric changes.
Constructing its Out/MCG group and proving orbit classification is deferred. -/
def MarkingOrbit {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (rho sigma : MarkedRepresentation P) : Prop :=
  ∃ a : MulAut (Deck R.val), GeometricMarkingChange P a ∧
    ∃ h : PSL2, ∀ b : Deck R.val, sigma.val.hom b = h⁻¹ * rho.val.hom (a b) * h

/-- Same oriented unmarked quotient WITH labeled peripheral classes.
Image conjugacy alone would forget the labels on G.Moduli g n 0. -/
def LabelledImageEquivalent {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (rho sigma : MarkedRepresentation P) : Prop :=
  ∃ h : PSL2,
    (∀ a : PSL2, a ∈ sigma.val.hom.range ↔ h * a * h⁻¹ ∈ rho.val.hom.range) ∧
    ∀ j, ∃ b : Deck R.val,
      sigma.val.hom (P.generator j) =
        h⁻¹ * (rho.val.hom b * rho.val.hom (P.generator j) * (rho.val.hom b)⁻¹) * h

/-- An explicit ordinary orbit-completeness specification. No proof is
supplied. Neither direction may be replaced by an incomplete selected list of
marking changes or by unlabeled image conjugacy. -/
def OrbitDictionary {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) : Prop :=
  ∀ rho sigma : MarkedRepresentation P,
    MarkingOrbit rho sigma ↔ LabelledImageEquivalent P rho sigma

/-- The full geometric re-marking quotient, as a set before any orbifold
measure construction or identification with the paper's G.Moduli. -/
def UnmarkedClass {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) := Quot (fun rho sigma : MarkedRepresentation P => MarkingOrbit rho sigma)

def toUnmarkedClass {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    (rho : MarkedRepresentation P) : UnmarkedClass P := Quot.mk _ rho

instance unmarkedClassTopology {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) : TopologicalSpace (UnmarkedClass P) :=
  inferInstanceAs (TopologicalSpace (Quot (fun rho sigma : MarkedRepresentation P => MarkingOrbit rho sigma)))

instance unmarkedClassMeasurable {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) : MeasurableSpace (UnmarkedClass P) := borel (UnmarkedClass P)

/-- Exact same-source oriented and labeled quotient compatibility. Γ may be
the canonical B.group of the existing source bundle. Q must additionally be
identified with the source's actual labeled cusp ends before a moduli
identification is claimed. No isometry, arbitrary curve, or measure is a field. -/
def IsSameLabelledSource {R : CofiniteSurfaceGroup} {n : ℕ}
    (P : PeripheralSystem R.val n) (rho : MarkedRepresentation P)
    (Γ : SurfaceGroup) (Q : PeripheralSystem Γ n) : Prop :=
  ∃ h : PSL2,
    (∀ a : PSL2, a ∈ Deck Γ ↔ h * a * h⁻¹ ∈ rho.val.hom.range) ∧
    ∀ j, ∃ b : Deck R.val,
      (Q.generator j : PSL2) =
        h⁻¹ * (rho.val.hom b * rho.val.hom (P.generator j) * (rho.val.hom b)⁻¹) * h

end WP.V5.Local.FN
