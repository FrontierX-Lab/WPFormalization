import Papers.WP.Proof.Local.CoreEnds.PeripheralHomology
import Papers.WP.Proof.Local.CoreEnds.ActualRankTwoCoreMarking

/-! One isolated ordinary finite-type Fuchsian core/end classification.
SOURCES.md and DERIVATION.md state the exact derived classical input. It
contains no short-window, common-carrier, tuple, WP or statistical result. -/
noncomputable section
set_option autoImplicit false
open Set
namespace WP.V5.Local.CoreEnds.Classical
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.CoreEnds

/-- A nonabelian two-generated torsion-free discrete Fuchsian surface has
finite-type core either a three-ended sphere or a one-ended torus. The
catalog is of the literal physical ends and the marking is of its own
actual Abelianization, with physical boundary orientations.

Classical derived source: Heins (1964), Theorems 1.1 and 10.1; the standard
funnel/cusp decomposition in Borthwick–Judge–Perry (2005), pp.485–487;
finite-type oriented surface classification and Hatcher Theorem 2A.1.
See the full geometric and peripheral normalization derivation, rather
than treating this as a quoted verbatim theorem from one of those texts. -/
theorem two_generator_core_marking (Gamma : SurfaceGroup) (a b : Deck Gamma)
    (hgen : Subgroup.closure ({a,b} : Set (Deck Gamma)) = ⊤) (hn : ¬Commute a b) :
    Nonempty (PantsCoreMarking Gamma) ∨ Nonempty (TorusCoreMarking Gamma) := by
  exact actual_two_generator_core_marking Gamma
    (WP.V5.Stage1.CoherentLift.surfaceLift Gamma) a b hgen hn

end WP.V5.Local.CoreEnds.Classical
