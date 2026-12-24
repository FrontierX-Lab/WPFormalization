import Papers.WP.Proof.Local.CarrierCounting.Volumes
import Papers.WP.Proof.Local.GenuineCutFamily.ClassicalConsumer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.Stage1.CarrierCount
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {g n r : ℕ} (D : MulticurveCutData n r) (W : ℝ)
  (beta : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass
    (chosenSourceLift (A.model g n X).surface).group)
  (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- The literal ordered true-cut count. Each actual cut is counted ONCE,
and ALL eligible roots of ITS OWN actual descriptor are counted. No decoder,
root selector, carrier bijection or unknown expected-count bound is data. -/
def actualOrderedRootCount (M : ℕ) (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ := by
  classical
  exact ∑'sigma : Window (A.model g n X) r W,
    if Nonempty (MulticurveCutData.Isomorphism
      (descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) sigma) D) then
      ((eligibleRoots (descriptor (A.model g n X) (hcA g n X)
        (chosenSourceLift (A.model g n X).surface) (beta X) sigma) M).card : ℝ≥0∞) else 0

/-- Whole descriptor covariance identifies the genuine count with ONE
constant full-Aut observable; no chosen component must be fixed by Aut. -/
theorem actualOrderedRootCount_eq_trueShapeSum (M : ℕ)
    (F : ∀p : ActualPoint A hcA beta D W,
      PieceTuple (G := G) D (actualLengths A hcA beta D W p).val) :
    actualOrderedRootCount A hcA D W beta M=
      trueShapeSum A hcA beta D W W0 S0 st F
        (fun _ => ((eligibleRoots D M).card : ℝ≥0∞)) := by
  classical
  funext X
  unfold actualOrderedRootCount trueShapeSum
  apply tsum_congr
  intro sigma
  split_ifs with hi
  · exact congrArg (fun t : ℕ => (t : ℝ≥0∞)) (eligibleRoots_card_isomorphism hi.some M)
  · rfl

include S0 st in
/-- OWN constant-root-count consumer of the already produced actual full cut
family and the existing exact generic disintegration law. No raw selector is
asserted Borel. The conclusion is actual ordered-cut counting, not yet a
carrier bijection, a k! assertion, or its O(g) asymptotic estimate. -/
theorem actual_ordered_root_count_wp_integral (M : ℕ) (hg : WP.Stable g n)
    (hLabels : SourceLabelsAgree A hcA beta W0 hg) (h11 : (g,n)≠(1,1)) (h20 : (g,n)≠(2,0))
    (hConnected : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c)+r+1=g+D.components) :
    Measurable (actualOrderedRootCount A hcA D W beta M) ∧
    (∫⁻X,actualOrderedRootCount A hcA D W beta M X ∂G.wpMeasure g n (fun _=>0)) =
      (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
          (((eligibleRoots D M).card : ℝ≥0∞) *
            ∏ c, ENNReal.ofReal (wpVolume G (D.genus c) (D.boundaryCount c)
              (D.boundaryLengths x.val c))) *
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  obtain ⟨F,_hF,hInt⟩ := WP.V5.ReindexedCut.actual_genuine_child_integration A hcA W0 S0 D W beta st hg
    hLabels h11 h20 hConnected hEuler
  let psi : CutModuli (W0 := W0) (D := D) S0 st → ℝ≥0∞ :=
    fun _ => ((eligibleRoots D M).card : ℝ≥0∞)
  have hInv : InvariantObservable W0 S0 D st psi := fun _ _ _ => rfl
  obtain ⟨hMeas,_hInner,hLaw⟩ := hInt psi measurable_const hInv
  have heq := actualOrderedRootCount_eq_trueShapeSum A hcA W0 S0 D W beta st M F
  refine ⟨by rw [heq];exact hMeas,?_⟩
  rw [heq,hLaw]
  congr 1
  apply lintegral_congr
  intro x
  rw [show (∫⁻Y : PieceTuple (G := G) D x.val, psi ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) =
      ((eligibleRoots D M).card : ℝ≥0∞) *
        ∏c,ENNReal.ofReal (wpVolume G (D.genus c) (D.boundaryCount c)
          (D.boundaryLengths x.val c)) from
    actual_child_root_count_integral G D st M x.val (fun e => (x.property e).le)]

end WP.V5.Stage1.CarrierCount
