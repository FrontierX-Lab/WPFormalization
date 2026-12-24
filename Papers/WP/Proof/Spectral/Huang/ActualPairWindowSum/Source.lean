import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.Finite

/-! The ORIGINAL unbased nonsimple product is now controlled by a literal
FINITE ordered-window AH two-root expression with its EXACT inverse r!,
plus the original overlap term. No statistical limit, cardinal estimate,
weak orbit tag or desired geometric dictionary is supplied as an input. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v u0 v0 w0
open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal
namespace WP.V5.AHPairWindows
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.NSSecond WP.V5.OrbitalPartition WP.V5.AHCommonMinimum WP.V5.AHPairCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v}) (hc:B.surface.domain=univ)
  (l:SL2Lift (sourceDeck B.surface))
local instance sourcePairWindowDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance sourcePairWindowFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ} (beta:Fin n≃ParabolicCuspClass l.group)
variable {Psi:WP.PsiTheory} {G:WeilPeterssonGeometry.{u0,v0} Psi}
  {H:HyperbolicCurveGeometry.{u0,v0,w0} G} {A:AmbientRealization H}
  {hcA:CompleteAmbient A} {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB)
  (h:DeckRegularity B.surface)
include W0 h

/-- Actual ORIGINAL NS disjoint contribution is bounded by the finite
ALL-window two-root source, with r0/full upper endpoint and inverse r!
preserved. All root values are literal ALLnu AH on the SAME actual pieces. -/
theorem original_disjoint_nonsimple_pairs_le_finite_windows
    (f q:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) (hq:∀x,0≤q x):
    ENNReal.ofReal (∑gamma∈nonsimpleCatalogue B T,∑delta∈nonsimpleCatalogue B T,
      if Disjoint (B.curves.trace gamma.val) (B.curves.trace delta.val) then
        primitiveWeight B f T gamma.val*primitiveWeight B q T delta.val else 0)≤
    ∑r∈Finset.range (2*(JointTopology.eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑'s:Window B r (2*T),windowPairOrbitalSum B hc l beta s
        (JointTopology.eulerCap (4*T)) f q T T:=by
  have hBound:=original_disjoint_nonsimple_pairs_le_actual_catalogue B hc l beta W0 h f q T hf hq
  rw [actual_pair_target_sum_eq_catalogue B hc l beta f q T] at hBound
  rw [←actual_inverse_factorial_orbital_pair_orderings_finite B hc l beta
    (W:=2*T) (JointTopology.eulerCap (4*T)) f q T T] at hBound
  exact hBound

/-- The original unbased nonsimple product, including every positive
repetition, admits the genuine finite two-root source bound plus its literal
intersecting/coincident remainder. Only this NN branch assumes H1,H2>=0. -/
theorem original_nonsimple_product_le_finite_windows_add_overlap
    (f q:ℝ→ℝ) (T:ℝ) (hf:∀x,0≤f x) (hq:∀x,0≤q x):
    ENNReal.ofReal (nonsimpleOrbital B f T*nonsimpleOrbital B q T)≤
    (∑r∈Finset.range (2*(JointTopology.eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
      ∑'s:Window B r (2*T),windowPairOrbitalSum B hc l beta s
        (JointTopology.eulerCap (4*T)) f q T T)+
      ENNReal.ofReal |intersectingPairSum B f q T|:=by
  have hBound:=original_nonsimple_product_le_actual_catalogue_add_overlap B hc l beta W0 h f q T hf hq
  rw [actual_pair_target_sum_eq_catalogue B hc l beta f q T] at hBound
  rw [←actual_inverse_factorial_orbital_pair_orderings_finite B hc l beta
    (W:=2*T) (JointTopology.eulerCap (4*T)) f q T T] at hBound
  exact hBound

end WP.V5.AHPairWindows
