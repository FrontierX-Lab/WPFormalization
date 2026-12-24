import Papers.WP.Proof.Local.TightParityChart
import Papers.WP.Proof.Local.TightParityCapped
import Papers.WP.Proof.Tight.JointTightTopology

/-! Three filled boundary words related by multiplication force separation. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightParity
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

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open TightGeometry TightTopology TightFilledStable TightDescriptor

variable {g p n k : ℕ} {L : Fin p → ℝ} {K : Fin n → ℝ}
  {X : TightSurface jointGeometry g p n L K}
local notation "R₀" => actualWPReference g (p+n) (wpSlice_admissible X).1
local notation "P₀" => actualWPPeripheral g (p+n) (wpSlice_admissible X).1
local notation "C₀" => cappedWord (p := p) (k := n) (P₀)
local notation "G₀" => geodesics.Geodesic g p n L K X

def Seen (γ : Fin k → G₀) (x : Deck (R₀).val) : Prop :=
  ∃ i, (C₀) (referenceUnorientedWord x) = geodesics.cap (γ i)

set_option maxHeartbeats 2000000 in
-- Compare the labelled cut in the orbit partition to the reference axes.
theorem character (γ : Fin k → G₀) (h : geodesics.GoodTuple γ) (hs : Stable g p)
    (hn : ¬topology.Separating γ) :
    ∃ F : Deck (R₀).val →* Values, ∀ x, Seen γ x → F x = bit := by
  obtain ⟨o,ho,_⟩ := topology.orbit_partition X γ hs h
  obtain ⟨_,u,hu,hw,⟨I⟩⟩ := (orbit_iff o X γ).mp ho
  have hq : (diagram (wpSlice_admissible X).1 u hu).components ≤ 1 := by
    have hc : (diagram (wpSlice_admissible X).1 u hu).components =
        (topology.cut o).components := by
      simpa only [Fintype.card_fin, fill] using Fintype.card_congr I.vertexEquiv
    rw [hc]
    exact Nat.le_of_not_gt fun h' => hn ⟨o,ho,h'⟩
  obtain ⟨F,hp,hf⟩ := all (R := R₀) (P₀) u (dual (wpSlice_admissible X).1 u hu hq)
  refine ⟨F,?_⟩
  rintro x ⟨i,hi⟩
  exact cap (R := R₀) (Q := P₀) F hp
    ((congrArg (C₀) (hw i)).trans hi.symm) (hf i)

theorem separating (γ : Fin k → G₀) (h : geodesics.GoodTuple γ) (hs : Stable g p)
    {x y : Deck (R₀).val} (hx : Seen γ x) (hy : Seen γ y) (hz : Seen γ (x * y)) :
    topology.Separating γ := by
  by_contra hn
  obtain ⟨F,hF⟩ := character γ h hs hn
  exact three F (hF x hx) (hF y hy) (hF (x*y) hz)

end WP.V5.GenuineChildCut.TightParity
end
