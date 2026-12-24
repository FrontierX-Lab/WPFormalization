import Papers.WP.Proof.Local.WeilPetersson.MarkedRepresentations
import Papers.WP.Proof.Local.Joint.PrimitiveAxes
import Papers.WP.Proof.Geometry.HyperbolicAxis
import Mathlib.Topology.Connected.Clopen

/-! Literal reference-axis cuts and physical PSL deformation relations.
Vertex/edge groups below are actual stabilizers of actual regions in ℍ.
No arbitrary splitting or R^N action is accepted as a twist operation.
All extension/presentation specifications remain uninhabited. -/

noncomputable section
set_option autoImplicit false
universe u
open scoped UpperHalfPlane MatrixGroups Pointwise
open Set Topology
namespace WP.V5.Local.FN
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

def axisWall {Γ : SurfaceGroup} (a : PSLAxis Γ) : Set ℍ := range a.axis

def translatedWalls {Γ : SurfaceGroup} (a : PSLAxis Γ) : Set ℍ :=
  ⋃ b : Deck Γ, (fun z : ℍ => (b : PSL2) • z) '' axisWall a

def cutComplement {Γ : SurfaceGroup} (a : PSLAxis Γ) : Set ℍ := (translatedWalls a)ᶜ

abbrev CutPoint {Γ : SurfaceGroup} (a : PSLAxis Γ) := ↥(cutComplement a)
abbrev CutComponent {Γ : SurfaceGroup} (a : PSLAxis Γ) := ConnectedComponents (CutPoint a)

def componentRegion {Γ : SurfaceGroup} (a : PSLAxis Γ) (c : CutComponent a) : Set ℍ :=
  Subtype.val '' {z : CutPoint a | ConnectedComponents.mk z = c}

def componentStabilizer {Γ : SurfaceGroup} (a : PSLAxis Γ) (c : CutComponent a) :
    Subgroup (Deck Γ) := MulAction.stabilizer (Deck Γ) (componentRegion a c)

def wallStabilizer {Γ : SurfaceGroup} (a : PSLAxis Γ) : Subgroup (Deck Γ) :=
  MulAction.stabilizer (Deck Γ) (axisWall a)

/-- Actual adjacent components, a concrete axis normalization and ordinary
simple-lift geometry. The field equalities refer to the fixed deck action.
The cyclic edge subgroup is not an independently selected abstract group. -/
structure CutSides {Γ : SurfaceGroup} (a : PSLAxis Γ) where
  normalization : SL(2, ℝ)
  normalizedAxis : ∀ t, a.axis t = normalization • WP.Geometry.HyperbolicModel.Axial.axis t
  simpleLifts : ∀ b : Deck Γ,
    Disjoint (axisWall a) ((fun z : ℍ => (b : PSL2) • z) '' axisWall a) ∨
      (fun z : ℍ => (b : PSL2) • z) '' axisWall a = axisWall a
  left : CutComponent a
  right : CutComponent a
  leftFrontier : axisWall a ⊆ frontier (componentRegion a left)
  rightFrontier : axisWall a ⊆ frontier (componentRegion a right)
  leftSide : componentRegion a left ⊆
    (fun z : ℍ => normalization • z) '' {z : ℍ | z.re < 0}
  rightSide : componentRegion a right ⊆
    (fun z : ℍ => normalization • z) '' {z : ℍ | 0 < z.re}
  edgeCyclic : wallStabilizer a = Subgroup.zpowers a.deck
  edgeLeft : wallStabilizer a ≤ componentStabilizer a left
  edgeRight : wallStabilizer a ≤ componentStabilizer a right

def IsSeparatingCut {Γ : SurfaceGroup} {a : PSLAxis Γ} (D : CutSides a) : Prop :=
  ∀ b : Deck Γ,
    (fun z : ℍ => (b : PSL2) • z) '' componentRegion a D.left ≠ componentRegion a D.right

def edgeToLeft {Γ : SurfaceGroup} {a : PSLAxis Γ} (D : CutSides a) :
    wallStabilizer a →* componentStabilizer a D.left := Subgroup.inclusion D.edgeLeft

def edgeToRight {Γ : SurfaceGroup} {a : PSLAxis Γ} (D : CutSides a) :
    wallStabilizer a →* componentStabilizer a D.right := Subgroup.inclusion D.edgeRight

/-- Amalgam universal property for the ACTUAL adjacent component stabilizers
and their ACTUAL cyclic wall group. This is a normal Bass--Serre certificate,
not a chosen isomorphic splitting with unspecified geometric inclusions. -/
def SeparatingPresentation {Γ : SurfaceGroup} {a : PSLAxis Γ} (D : CutSides a) : Prop :=
  IsSeparatingCut D ∧ ∀ (K : Type u) [Group K]
    (f : componentStabilizer a D.left →* K) (g : componentStabilizer a D.right →* K),
    (∀ e : wallStabilizer a, f (edgeToLeft D e) = g (edgeToRight D e)) →
    ∃! h : Deck Γ →* K,
      (∀ v : componentStabilizer a D.left, h v.val = f v) ∧
      (∀ v : componentStabilizer a D.right, h v.val = g v)

/-- A genuine stable letter transports these actual adjacent components.
The second edge embedding is fixed conjugation by that same deck element. -/
structure NonseparatingSides {Γ : SurfaceGroup} {a : PSLAxis Γ} (D : CutSides a) where
  stableLetter : Deck Γ
  sideImage : (fun z : ℍ => (stableLetter : PSL2) • z) '' componentRegion a D.left =
    componentRegion a D.right
  conjugateEdgeLeft : ∀ e : wallStabilizer a,
    stableLetter⁻¹ * e.val * stableLetter ∈ componentStabilizer a D.left

def edgeConjugateLeft {Γ : SurfaceGroup} {a : PSLAxis Γ} {D : CutSides a}
    (S : NonseparatingSides D) : wallStabilizer a →* componentStabilizer a D.left where
  toFun e := ⟨S.stableLetter⁻¹ * e.val * S.stableLetter, S.conjugateEdgeLeft e⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' x y := by apply Subtype.ext; simp [mul_assoc]

/-- The exact HNN extension property, tied to actual component/wall
stabilizers and the actual stable letter. No inhabitant is supplied. -/
def NonseparatingPresentation {Γ : SurfaceGroup} {a : PSLAxis Γ} {D : CutSides a}
    (S : NonseparatingSides D) : Prop :=
  ∀ (K : Type u) [Group K] (f : componentStabilizer a D.left →* K) (k : K),
    (∀ e : wallStabilizer a, k⁻¹ * f (edgeToLeft D e) * k = f (edgeConjugateLeft S e)) →
    ∃! h : Deck Γ →* K,
      h S.stableLetter = k ∧ ∀ v : componentStabilizer a D.left, h v.val = f v

def physicalLength (b : PSL2) : ℝ := sInf (range fun z : ℍ => dist z (b • z))

/-- The diagonal matrix moves by physical hyperbolic length t, since its
eigenvalues are exp(±t/2). It is not an angle-normalized twist. -/
def physicalAxisTranslation (P : SL(2, ℝ)) (t : ℝ) : PSL2 :=
  QuotientGroup.mk (P * WP.Geometry.HyperbolicModel.Axial.diagonal t * P⁻¹)

/-- Coorientation of the image of the same actual reference deck element. -/
def NormalizesImageAxis {R : CofiniteSurfaceGroup} (rho : Representation R)
    (a : Deck R.val) (P : SL(2, ℝ)) : Prop :=
  0 < physicalLength (rho.hom a) ∧
    rho.hom a = physicalAxisTranslation P (physicalLength (rho.hom a))

/-- Literal separating deformation relation: fix one actual vertex group
and conjugate the other by the physical axial translation. -/
def SeparatingTwistRelation {R : CofiniteSurfaceGroup} {a : PSLAxis R.val}
    (D : CutSides a) (rho sigma : Representation R) (P : SL(2, ℝ)) (t : ℝ) : Prop :=
  NormalizesImageAxis rho a.deck P ∧
    (∀ v : componentStabilizer a D.left, sigma.hom v.val = rho.hom v.val) ∧
    ∀ v : componentStabilizer a D.right,
      sigma.hom v.val = physicalAxisTranslation P t * rho.hom v.val * (physicalAxisTranslation P t)⁻¹

/-- Literal nonseparating relation for the chosen HNN convention
s⁻¹ a s=b: fix the actual vertex group and multiply the stable letter on
the LEFT by the centralizing physical axial translation. -/
def NonseparatingTwistRelation {R : CofiniteSurfaceGroup} {a : PSLAxis R.val}
    {D : CutSides a} (S : NonseparatingSides D) (rho sigma : Representation R)
    (P : SL(2, ℝ)) (t : ℝ) : Prop :=
  NormalizesImageAxis rho a.deck P ∧
    (∀ v : componentStabilizer a D.left, sigma.hom v.val = rho.hom v.val) ∧
    sigma.hom S.stableLetter = physicalAxisTranslation P t * rho.hom S.stableLetter

end WP.V5.Local.FN
