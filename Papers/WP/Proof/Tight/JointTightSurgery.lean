import Papers.WP.Proof.Tight.JointTightMarkedArc

/-! The input of the single-arc surgery on the actual marked punctured surface. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightSurgery
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

open TightGeometry TightExtension

variable {g n : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "G₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X
local notation "L₀" => Fin.append (fun _ : Fin 0 => (0 : ℝ)) (fun _ : Fin n => 0)
local notation "P₀" => actualWPPeripheral g (0 + n) (wpSlice_admissible X).1
local notation "q₀" => marking g (0 + n) (L₀) X
local notation "Y" ρ:max => fun d : Deck (BorderedWP.markedImage ρ) =>
  cappedWord (p := 0) (k := n) (P₀)
    (referenceUnorientedWord ((TightWords.deckEquiv ρ).symm d))

def Ready : Prop :=
  ∀ {r k : ℕ}, 2 ≤ g → geodesics.NoSimpleLengthTies (X := X) →
    ∀ Γ : Fin r → G₀, geodesics.GoodTuple Γ →
    ∀ B H : ℝ, 0 ≤ B → 0 ≤ H → (∀ i, geodesics.length (Γ i) ≤ B) →
    ∀ ρ : BorderedWP.MarkedRepresentation (P₀) (L₀), toMarkedClass ρ = (q₀) →
    ∀ A : Fin k → PSLAxis (BorderedWP.markedImage ρ), IsSimpleCut _ A →
    (∀ i, (A i).period ≤ B) →
    (∀ i, ∃ j, (Y ρ) (A j).deck = geodesics.cap (Γ i)) →
    k ≤ r + 1 → Injective (fun j => (Y ρ) (A j).deck) →
    (∀ i, (A i).deck ∉ TightTrace.kernel ρ) →
    TightShortArc.Arc A (TightTrace.kernel ρ) H →
    ∃ m ≤ 3, Extras X Γ m (2 * (B + H))

end WP.V5.GenuineChildCut.TightSurgery
end
