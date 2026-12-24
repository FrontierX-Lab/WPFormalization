import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningWeakBounds
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.ComponentImages

/-! Lemma Q.1 for every original ordered short cut with a Neumann gap
on its actual pieces. The piece lifts and signed collar catalogue are
constructed before taking the test function. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.PruningCutTreeBasic

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.PreassignedCut WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Stage1.OriginalNativeSidePairs WP.V5.Stage1.LeafNeighborhood
open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets

universe u v w z
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance q1OriginalDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance q1OriginalFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F₀" => physicalCut A X κ
local notation "F" => cutClasses (B).surface hc (B).curves l F₀
local notation "R" => CutComponentRealization.piece (Cuts.cut o X κ hκ)
local notation "Q" => IntrinsicULift.sourceFiniteCutPiece B hc l F₀
  (physicalCut_simple A T AC o X κ hκ) (physicalCut_disjoint A T AC o X κ hκ)

/-- Q.1 with the physical collar lengths, original Neumann gap and whole
weak form domain. The source cut supplies the native piece placement
and original side matching for every component. -/
theorem original_q1_for_every_short_cut
    (δ b γ : ℝ) (hb : 0 < b) (hshort : ∀ i, H.length (κ i) ≤ δ)
    (hδb : δ < b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hgap : ∀ (z : ℍ) (hz : z ∈ cutOpen l.group F),
      originalNeumannVarianceGap (pieceGroup l.group F z)
        (pieceDomain l.group F z) (pieceDomain_interior_nonempty l.group F z hz) γ) :
    ∃ (p : Fin (T.cut o).components → ℍ) (hp : ∀ i, p i ∈ cutOpen l.group F)
      (e : ∀ i, SameImageCompletionData (Q (p i) (hp i)) (R i)),
      ∀ (f : OrbitSurface l.group → ℂ) (hf : MemLp f 2 (OrbitSurface.area l.group)),
        weakEnergy l.group f < ⊤ →
          OriginalWeakCutTreeBasicBounds A T AC Cuts o X κ hκ l p hp e b γ f hf := by
  choose p hp hY using fun i => exists_original_component_native_image A T AC o X κ hκ l
    (Cuts.cut o X κ hκ) i
  obtain ⟨e, hproof⟩ := original_q8_on_weak_for_cut A T AC Cuts o X κ hκ l
    p hp hY b hb (fun i => (hshort i).trans_lt hδb) hsmall
    (ActualOperator.closedDifferentialGraph_singleValued l.group) γ hγ hγ₁
    (fun i => hgap (p i) (hp i))
  exact ⟨p, hp, e, hproof⟩

end WP.V5.Stage1.PruningCutTreeBasic
