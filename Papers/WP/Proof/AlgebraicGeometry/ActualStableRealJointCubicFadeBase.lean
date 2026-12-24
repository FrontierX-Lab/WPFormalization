import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendVariation

/-! Read the ordinary WP density in the moment coordinate without a turning form. -/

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

def baseWeight (j : ℕ) (x : ℝ) := ((j : ℝ)+1) * x ^ j

theorem base_continuous (j : ℕ) : Continuous (baseWeight j) := by
  unfold baseWeight
  fun_prop

def baseDensity (f : ℝ → ℝ) (l : C) (y : V) :=
  f (K.momentAt l y) * ((W₁).weight l y * liouville ((Q₁) ((W₁).chart l) y))

def baseLayer (f : ℝ → ℝ) (k : ℕ) (l : C) (x : V) :=
  let i := (W₁).chart l
  f (K.momentAt l x) * (interior hr i).indicator
    (fun y => (W₁).weight l y * K.barrier k i y * liouville ((Q₁) i y)) x

theorem base_stationary (i : J₀) {x : V} (hx : x ∈ K.strip i) :
    liouville ((Q₁) i x) =
      ∑ j ∈ Finset.range d₀, baseWeight j (K.moment i x) *
        bendCoeff ((Q₁) i x - K.moment i x • K.bending i x)
          (K.bending i x) (K.connection i x) (fderiv ℝ (K.moment i) x) j := by
  have h := bendCoeff_shift ((Q₁) i x - K.moment i x • K.bending i x)
    (K.bending i x) (K.connection i x) (fderiv ℝ (K.moment i) x) (K.moment i x) 0
  rw [sub_add_cancel,bendCoeff_zero] at h
  have h' := K.stationary_strip i hx 0
  rw [zero_smul,add_zero] at h'
  simpa only [h',Nat.zero_add,Nat.sub_zero,Nat.choose_one_right,Nat.cast_add,
    Nat.cast_one,baseWeight] using h

set_option maxHeartbeats 1500000 in
-- The unshifted WP density is the degree-zero coefficient after Taylor translation.
theorem base_expand {f : ℝ → ℝ} (hf : OnStrip (a / 2) f) (k : ℕ) (l : C) (y : V) :
    K.baseLayer f k l y = ∑ j ∈ Finset.range d₀, (1 : ℝ) *
      K.frozenBend (fun x => f x * baseWeight j x) j k l y := by
  unfold baseLayer frozenBend monitor momentAt
  dsimp only
  by_cases hy : y ∈ interior hr ((W₁).chart l)
  · simp only [Set.indicator_of_mem hy]
    by_cases hm : K.moment ((W₁).chart l) y < a / 2
    · rw [K.base_stationary _ (show y ∈ K.strip ((W₁).chart l) from ⟨hy,hm⟩),
        Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    obtain ⟨u,v,_,hv,he⟩ := hf
    have hz := he (K.moment ((W₁).chart l) y) (fun h => hm (h.2.trans hv))
    simp only [hz,zero_mul,mul_zero,Finset.sum_const_zero]
  simp only [Set.indicator_of_notMem hy,mul_zero,Finset.sum_const_zero]

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
