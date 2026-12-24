import Papers.WP.Proof.Tight.JointTightLarge
import Papers.WP.Proof.Tight.JointTightFactors

/-! A window of radius at most twice the excluded systole contains no nonsimple tight word. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightThin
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

open TightGeometry TightTopology WP.Tight.SpectrumTupleExtensions

variable {g n r : ℕ} (X : TightSurface jointGeometry g 0 n (fun _ => 0) (fun _ => 0))
local notation "C₀" => geodesics.Geodesic g 0 n (fun _ => 0) (fun _ => 0) X

open TightExtension
open TightLarge

theorem simple {s ε B : ℝ} (hs : 0 < s) (hB : B ≤ 2 * ε)
    (ht : geodesics.NoSimpleLengthTies (X := X))
    (hshort : ∀ γ : C₀, geodesics.primitive γ → geodesics.IsTight γ → geodesics.simple γ →
      s * ε < geodesics.length γ)
    (γ : C₀) (hp : geodesics.primitive γ) (hu : geodesics.IsTight γ)
    (hl : geodesics.length γ ≤ s * B) : geodesics.simple γ := by
  by_contra hn
  have h := TightFactors.longer X (s * ε) ht hshort γ hp hu hn
  linarith [mul_le_mul_of_nonneg_left hB hs.le]

theorem extend_no_short (ha : Arc X) (hg : 2 ≤ g)
    (s ε B : ℝ) (hs : 0 < s) (hsmall : B ≤ 2 * ε)
    (ht : geodesics.NoSimpleLengthTies (X := X))
    (Γ : Fin r → C₀) (h : geodesics.GoodTuple Γ)
    (hΓ : ∀ i, geodesics.length (Γ i) ≤ s * B)
    (hshort : ∀ γ : C₀, geodesics.primitive γ → geodesics.IsTight γ → geodesics.simple γ →
      s * ε < geodesics.length γ)
    (hbad : BadConfiguration geodesics X (s * B)) :
    ∃ m : ℕ, m ≤ 4 ∧ Extras X Γ m (4 * (s * B)) := by
  have hc := simple X hs hsmall ht hshort
  rcases hbad with ⟨γ, hp, hu, hl, hn⟩ | ⟨γ, δ, hn, hp, hp', hu, hu', hl, hl', hd⟩
  · exact (hn (hc γ hp hu hl)).elim
  exact pair X ha hg ht (s * B) Γ h hΓ γ δ hn hp hp' hu hu'
    (hc γ hp hu hl) (hc δ hp' hu' hl') hl hl' hd

end WP.V5.GenuineChildCut.TightThin
end
