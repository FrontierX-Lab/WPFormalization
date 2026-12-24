import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingWallCorrespondence
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPairAction

/-! The marking action on the paired return words is covariant for their two lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements




open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open BasedPair

abbrev Words (S : Fixed) := Label (Deck (actualWPReference S.g S.n S.hs).val)

variable {S : Fixed}

def readWords (y : S.X) : S.Words → ℝ × ℝ :=
  Quot.lift (fun ρ : S.Reps => lengths ρ) (by
    rintro ρ τ ⟨u, h⟩
    funext l
    induction l using Quotient.inductionOn with
    | _ p =>
      change (physicalLength (ρ.val.hom p.2), physicalLength (ρ.val.hom (p.2 * p.1))) =
        (physicalLength (τ.val.hom p.2), physicalLength (τ.val.hom (p.2 * p.1)))
      have hc (g : PSL2) : physicalLength (u⁻¹ * g * u) = physicalLength g := by
        simpa only [inv_inv] using physicalLength_conjugate g u⁻¹
      rw [h, h, hc, hc]) y

theorem readWords_move (y : S.X) (g : S.G) (p : S.Words) :
    readWords (S := S) (g⁻¹ • y) p = readWords (S := S) y (g • p) := by
  let _ := S.M.inner_normal
  have hs : Function.Surjective (mappingClassOf S.P S.M) :=
    QuotientGroup.mk'_surjective S.M.inner
  obtain ⟨a, rfl⟩ := hs g
  obtain ⟨ρ, rfl⟩ := Quot.exists_rep y
  rw [← map_inv]
  induction p using Quotient.inductionOn with
  | _ p =>
    change (_, physicalLength (ρ.val.hom (a.val (p.2 * p.1)))) =
      (_, physicalLength (ρ.val.hom (a.val p.2 * a.val p.1)))
    rw [map_mul a.val]
    rfl

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
