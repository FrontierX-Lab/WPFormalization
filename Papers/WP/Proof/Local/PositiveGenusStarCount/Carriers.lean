import Papers.WP.Proof.Local.PositiveGenusStarCount.Count

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped BigOperators Classical ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveStarCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.Critical WP.RandomGeometry WP.V5.BoundedCodes
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.LabelledPositiveCount
open WP.V5.RawFibre
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ}
  (beta : Fin n≃WP.Geometry.HyperbolicCusps.ParabolicCuspClass l.group)

/-- A subset of the ORIGINAL physical carrier family, tested by its actual
complete cut record. It is not defined as an image of numerical codes. -/
abbrev PositiveCarriers (SP : SupportingPieceClassics B hc) (K M : ℕ) (W : ℝ) :=
  {Y : CarrierImage B hc SP // PositiveBound B hc l beta K M W
    (carrierRecord B hc l beta SP Y)}

def positiveCarrierStarKey (SP : SupportingPieceClassics B hc) {K M : ℕ} {W : ℝ}
    (Y : PositiveCarriers B hc l beta SP K M W) : PositiveStars B hc l beta K M W :=
  ⟨carrierRecord B hc l beta SP Y.val,Y.property⟩

theorem positiveCarrierStarKey_injective (SP : SupportingPieceClassics B hc)
    {K M : ℕ} {W : ℝ} :
    Function.Injective (positiveCarrierStarKey B hc l beta SP (K:=K) (M:=M) (W:=W)) := by
  intro Y Z he
  apply Subtype.ext
  exact carrierRecord_injective B hc l beta SP (congrArg Subtype.val he)

theorem positive_carrier_count_le_star_count (SP : SupportingPieceClassics B hc)
    (K M : ℕ) (W : ℝ) :
    (∑'_Y : PositiveCarriers B hc l beta SP K M W,(1:ℝ≥0∞))≤
      ∑'_q : PositiveStars B hc l beta K M W,(1:ℝ≥0∞) :=
  ENNReal.tsum_comp_le_tsum_of_injective
    (positiveCarrierStarKey_injective B hc l beta SP) (fun _=>1)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {SB : SourceBundle A hcA}
  (W0 : ClassicalWPSource SB) (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ} (hs : Stable g n)

theorem actual_positive_carrier_count_le_all_graph_count (K M : ℕ) (W : ℝ)
    (X : G.Moduli g n (fun _=>0)) (SP : SupportingPieceClassics (A.model g n X) (hcA g n X))
    (hlarge : 2*(M+K+1)+(K+1)+16≤g) :
    (∑'_Y : PositiveCarriers (A.model g n X) (hcA g n X)
      (WP.V5.Stage1.CoherentLift.chosenSourceLift (A.model g n X).surface)
      (sourceCuspEquiv W0 g n hs X) SP K M W,(1:ℝ≥0∞))≤
      actualAllPositiveGraphCount W0 T hs K M W X :=
  (positive_carrier_count_le_star_count _ _ _ _ SP K M W).trans
    (actual_positive_star_count_le_all_graph_count W0 T hs K M W X hlarge)

end WP.V5.Local.PositiveStarCount
