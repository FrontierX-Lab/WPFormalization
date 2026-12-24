import Papers.WP.Proof.Local.RankTwo.Independence
import Papers.WP.Proof.Local.CoreCover.BoundaryInheritance

/-! Actual geometric ends of the literal Nielsen core. These definitions
are not arbitrary conjugacy labels. Funnel axes must lie in the actual
frontier. Cusp generators are actual primitive nonidentity nonaxial PSL
isometries; freeness/torsion-freeness excludes elliptic elements. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CoreEnds
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreCover WP.V5.Local.RankTwo

/-- Every entry is a physical maximal cyclic geometric end subgroup.
A funnel entry carries its actual axis, not just an equal scalar length. -/
inductive CoreEnd (Gamma : SurfaceGroup) where
  | funnel (a : PSLAxis Gamma)
      (frontier_axis : range a.axis ⊆ frontier (coreDomain Gamma.val.group)) : CoreEnd Gamma
  | cusp (generator : Deck Gamma) (nonidentity : generator ≠ 1)
      (nonaxial : ¬IsAxial (generator : PSL2))
      (primitive : ∀ b : Deck Gamma, ∀ m : ℕ, 2 ≤ m → b^m ≠ generator) : CoreEnd Gamma

def CoreEnd.generator {Gamma : SurfaceGroup} : CoreEnd Gamma → Deck Gamma
  | .funnel a _ => a.deck
  | .cusp g _ _ _ => g

/-- Literal geometric peripheral predicate for a NONTRIVIAL element.
The hyperbolic branch is exactly the actual convex-core frontier axis;
the other branch is actual parabolicity in a torsion-free discrete PSL group. -/
def CorePeripheral (Gamma : SurfaceGroup) (g : Deck Gamma) : Prop :=
  (IsAxial (g : PSL2) ∧ axisSet (g : PSL2) ⊆ frontier (coreDomain Gamma.val.group)) ∨
  (g ≠ 1 ∧ ¬IsAxial (g : PSL2))

/-- Ordinary finite-type convex-core/end dictionary. Completeness concerns
ALL physical peripheral elements, independent of any short word/tuple. -/
structure CoreEndCatalog (Gamma : SurfaceGroup) (n : ℕ) where
  ends : Fin n → CoreEnd Gamma
  exhaustive : ∀ g : Deck Gamma, CorePeripheral Gamma g →
    ∃ (i : Fin n) (b : Deck Gamma) (k : ℤ),
      g = b * (ends i).generator ^ k * b⁻¹

def pantsBoundaryH1 : Fin 3 → ℤ × ℤ := ![(1,0),(0,1),(-1,-1)]

/-- The isomorphism is of the SAME ACTUAL group abelianization and sends
its physical oriented boundary generators to the standard integral classes. -/
structure PantsCoreMarking (Gamma : SurfaceGroup) extends CoreEndCatalog Gamma 3 where
  h1 : H1Marking (Deck Gamma)
  boundaryH1 : ∀ i, Multiplicative.toAdd
    (h1 (Abelianization.of (ends i).generator)) = pantsBoundaryH1 i

/-- For the one-ended torus, the physical end generator is a commutator in
actual pi1, hence has zero actual abelianization. -/
structure TorusCoreMarking (Gamma : SurfaceGroup) extends CoreEndCatalog Gamma 1 where
  h1 : H1Marking (Deck Gamma)
  boundaryH1 : ∀ i, Multiplicative.toAdd
    (h1 (Abelianization.of (ends i).generator)) = 0

end WP.V5.Local.CoreEnds
