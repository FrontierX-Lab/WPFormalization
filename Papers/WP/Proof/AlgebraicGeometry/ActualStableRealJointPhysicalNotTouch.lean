import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalTouchRuns

/-! Positive turns with two nonperipheral sides miss every exterior adjacent wall. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut

open BasedPair

namespace OrderTrace

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))
    {A : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))} {a b : Deck R.val}

theorem notTouch (ha : Negative o ho A (δ a))
    (hs : 0 < level a b (BorderedWP.toMarkedClass ρ))
    (hb : ¬ labelled P b) (hc : ¬ labelled P (b*a)) :
    ¬ Touch hG o ho A (move hG (δ b) A) := by
  let _ : DiscreteTopology (Deck Γ) := (Γ).property.1
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) (Γ).property.2
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have hf := run_fix ρ l o ho (runs_inv _ _ _ (negative_runs _ _ _ ha))
  obtain ⟨x,hx,hm⟩ := ha
  rw [level_lift ρ l] at hs
  intro h
  obtain ⟨j,hu|hu⟩ := touch_runs hG o ho A (coreDomain_closed _) (coreDomain_convex _)
    (actual_boundary ρ) hx hm hf hs h
  · exact hb (run_label ρ l o ho hu)
  rw [← map_mul] at hu
  exact hc (run_label ρ l o ho hu)

theorem inner_of_active (ha : Negative o ho A (δ a))
    (h : active (event hG o ho A) (move hG (δ b) A))
    (hs : 0 < level a b (BorderedWP.toMarkedClass ρ))
    (hb : ¬ labelled P b) (hc : ¬ labelled P (b*a)) : Inner ρ l o ho (A := A) a b :=
  ⟨ha,h,notTouch ρ l o ho ha hs hb hc,hs⟩

end OrderTrace
end WP.Geometry.HyperbolicGaps.Normal
