import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendVariation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicBendCapRing
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleFluxError

/-! Pass the same exhaustion through both sides of the first variation. -/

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

local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)

def masked (F : C → V → ℝ) (v : ℝ) : Prop :=
  (∀ᶠ j in atTop, ∀ l, Integrable fun y => K.barrier j (i₀ l) y * F l y) ∧
  Tendsto (fun j => ∑ l, ∫ y, K.barrier j (i₀ l) y * F l y) atTop (𝓝 v)

theorem masked_sum {ι : Type} [Fintype ι] (w : ι → ℝ) (F : ι → C → V → ℝ) (v : ι → ℝ)
    (h : ∀ i, K.masked (F i) (v i)) {G : C → V → ℝ}
    (he : ∀ l y, G l y = ∑ i, w i * F i l y) :
    K.masked G (∑ i, w i * v i) := by
  have hi := eventually_all.mpr (fun i => (h i).1)
  have hw (j : ℕ) (l : C) (y : V) :
      K.barrier j (i₀ l) y * G l y =
        ∑ i, w i * (K.barrier j (i₀ l) y * F i l y) := by
    rw [he,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  constructor
  · filter_upwards [hi] with j hj l
    simp_rw [hw]
    exact integrable_finsetSum _ (fun i _ => (hj i l).const_mul (w i))
  refine (tendsto_finsetSum Finset.univ (fun i _ => ((h i).2.const_mul (w i)))).congr' ?_
  filter_upwards [hi] with j hj
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [hw]
  rw [integral_finsetSum _ (fun i _ => (hj i l).const_mul (w i))]
  simp_rw [integral_const_mul]

theorem masked_sub {F G : C → V → ℝ} {v w : ℝ} (hF : K.masked F v) (hG : K.masked G w) :
    K.masked (fun l y => F l y - G l y) (v - w) := by
  constructor
  · filter_upwards [hF.1,hG.1] with j hf hg l
    simp_rw [mul_sub]
    exact (hf l).sub (hg l)
  refine (hF.2.sub hG.2).congr' ?_
  filter_upwards [hF.1,hG.1] with j hf hg
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp_rw [mul_sub]
  exact (integral_sub (hf l) (hg l)).symm

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
