import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendShell
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistBridgeContinuous

/-! Contract the physical form on the entire strip, including the rank-drop locus. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

local notation "hr₁" => stable_succ hr

local notation "J₀" => Index (families hr₁)
local notation "R₁" => comparisons hr₁
local notation "Z₁" => realDiagram R₁
local notation "B₁" => Cutoffs.detConnection (FiniteCover.cutoffs (fullCover hr)) (R₁) (frames hr₁)
local notation "V" => RealModel d₀

open Filter
open scoped _root_.Topology ContDiff
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource WP.V5.GenuineChildCut
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.SmoothCurves
open BorderedWP Origin Physical.Surgery Filter
open scoped _root_.Topology

local notation "P₁" => actualWPPeripheral g (n + 1) (stable_succ hr)
local notation "M₁" => actualGeometricMarkingGroup (P₁)
local notation "C₁" => actualBorderedInversePrecompositionAction (P₁) 0 (M₁)
local notation "D₁" => actualWPPants g (n + 1) (stable_succ hr)
local notation "F₁" => actualWPStableFN g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)
local notation "ν₁" => actualWPStableMeasure g (n + 1) (stable_succ hr) 0 (fun _ => le_rfl)

open Physical.Boundary

namespace MeasuredCut

variable {hr} {t : Fin n} {a : ℝ} (K : MeasuredCut hr t a)

local notation "X₁" => BorderedWP.MarkedClass (P₁) 0
local notation "G₁" => actualWPReference g (n + 1) (stable_succ hr)
local notation "mv" => BorderedWP.move (P₁) 0 (C₁)
local notation "π₁" => forgetMarking (P₁) 0
open Physical.Holonomy Weak


open Surface.Realizable WP.V5.Local.WeilPetersson
local notation "Lw" m:max w:max => (fun y => Outside.distance (m y) (Subtype.val w))

local notation "Ω₁" i:max x:max => K.N.metrics.curvature 0 i x
local notation "B₂" j:max i:max x:max => (K.N.metrics.curvature 0 + K.correctionForm j) i x

local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Q₁" => K.N.metrics.curvature 0

local notation "C" => Fin (Exists.choose (finite hr))

set_option maxHeartbeats 1250000 in
-- The turning direction exists on a dense set. Both volume readings are continuous.
theorem stationary_strip (i : J₀) {x : V} (hx : x ∈ K.strip i) (z : ℝ) :
    flux ((Q₁) i x + z • K.bending i x) 0 (K.connection i x)
      (fderiv ℝ (K.moment i) x) = liouville ((Q₁) i x + z • K.bending i x) := by
  have h := K.strip_pair i hx
  have hq := (scalar_closed hr K.N i hx.1.2).1.add (h.2.1.const_smul z)
  have hf := continuous_flux_at hq (continuousAt_const (y := (0 : Alt d₀ 2))) h.1
    ((K.strip_smooth i hx).continuousAt_fderiv one_ne_zero)
  have hg := (liouville_continuous _).continuousAt.comp hq
  by_contra hn
  obtain ⟨y,⟨τ,hθ,_,hQ,_,hT⟩,he⟩ :=
    ((K.strip_direction 0 i hx).and_eventually
      ((hf.sub hg).eventually_ne (sub_ne_zero.mpr hn))).exists
  apply he
  apply sub_eq_zero.mpr
  apply stationary_contraction _ _ _ hθ
  intro v
  rw [Pi.add_apply,Pi.smul_apply,ContinuousAlternatingMap.add_apply,
    ContinuousAlternatingMap.smul_apply,hT,smul_zero,add_zero,hQ]

theorem variation_strip (i : J₀) {x : V} (hx : x ∈ K.strip i) :
    bendLinear ((Q₁) i x) (K.connection i x) (fderiv ℝ (K.moment i) x) (K.bending i x) =
      deriv (fun z : ℝ => liouville ((Q₁) i x + z • K.bending i x)) 0 / 2 := by
  rw [bendLinear_deriv]
  simp_rw [K.stationary_strip i hx]

def variation (f : ℝ → ℝ) (k : ℕ) (l : C) (y : V) :=
  let i := (W₁).chart l
  f (K.moment i y) * (interior hr i).indicator (fun x =>
    (W₁).weight l x * K.barrier k i x *
      (deriv (fun z : ℝ => liouville ((Q₁) i x + z • K.bending i x)) 0 / 2)) y

theorem variation_eq {f : ℝ → ℝ} (hf : OnStrip (a / 2) f) :
    K.variation f = K.singleBend f := by
  funext k l y
  unfold variation singleBend
  dsimp only
  by_cases hi : y ∈ interior hr ((W₁).chart l)
  · rw [Set.indicator_of_mem hi,Set.indicator_of_mem hi]
    by_cases h : K.moment ((W₁).chart l) y < a / 2
    · rw [K.variation_strip _ (show y ∈ K.strip ((W₁).chart l) from ⟨hi,h⟩)]
    obtain ⟨u,v,_,hv,he⟩ := hf
    rw [he _ (fun hh => h (hh.2.trans hv)),zero_mul,zero_mul]
  rw [Set.indicator_of_notMem hi,Set.indicator_of_notMem hi]

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
