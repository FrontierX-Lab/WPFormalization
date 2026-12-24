import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadePass

/-! Stability of local convergence under the finite polarizations of a curvature term. -/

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

open Physical.Boundary
local notation "I" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "W" b:max => Cutoff.realSupport (FiniteCover.piece V₀ b)

variable (l : Fin (Exists.choose (finite hr)))

theorem passes_weight {F : V → Alt d₀ 2 → ℝ} (h : K.passes l F)
    {u : V → ℝ} (hu : ContinuousOn u (W l)) :
    K.passes l (fun x Q => u x * F x Q) := by
  intro f hf
  simpa only [Pi.mul_apply,mul_assoc] using h (f * u) (hf.mul hu)

theorem passes_sum {ι : Type} [Fintype ι] (F : ι → V → Alt d₀ 2 → ℝ)
    (h : ∀ i, K.passes l (F i)) :
    K.passes l (fun x Q => ∑ i, F i x Q) := by
  intro f hf
  have e (Q : V → Alt d₀ 2) :
      (W l).indicator (fun x => f x * ∑ i, F i x (Q x)) =
        fun x => ∑ i, (W l).indicator (fun y => f y * F i y (Q y)) x := by
    funext x
    by_cases h : x ∈ W l
    · simp only [Set.indicator_of_mem h,Finset.mul_sum]
    simp only [Set.indicator_of_notMem h,Finset.sum_const_zero]
  have hi j i (_ : i ∈ Finset.univ) := (h i f hf).1 j
  have hg i (_ : i ∈ Finset.univ) := (h i f hf).2.1
  simp_rw [e]
  refine ⟨fun j => integrable_finsetSum _ (hi j),integrable_finsetSum _ hg,?_⟩
  simp_rw [integral_finsetSum _ (hi _), integral_finsetSum _ hg]
  exact tendsto_finsetSum Finset.univ fun i _ => (h i f hf).2.2

theorem passes_add {F G : V → Alt d₀ 2 → ℝ} (h : K.passes l F) (h' : K.passes l G) :
    K.passes l (fun x Q => F x Q + G x Q) := by
  have hh : ∀ b : Bool, K.passes l (cond b F G) := by
    rintro (_|_)
    · exact h'
    exact h
  simpa only [Fintype.sum_bool,Bool.cond_true,Bool.cond_false] using K.passes_sum l _ hh

theorem passes_read {F : V → Alt d₀ 2 → ℝ} (h : K.passes l F)
    (hz : ∀ x, x ∉ W l → ∀ Q, F x Q = 0) :
    (∀ j, Integrable (fun x => F x (K.fadeCurv l j x))) ∧
    Integrable (fun x => F x ((Q₁) (I l) x)) ∧
    Tendsto (fun j => ∫ x, F x (K.fadeCurv l j x))
      atTop (𝓝 (∫ x, F x ((Q₁) (I l) x))) := by
  have e (Q : V → Alt d₀ 2) :
      (W l).indicator (fun y => 1 * F y (Q y)) = (fun y => F y (Q y)) := by
    funext x
    by_cases hx : x ∈ W l
    · rw [Set.indicator_of_mem hx,one_mul]
    rw [Set.indicator_of_notMem hx,hz x hx]
  have hh := h (fun _ => 1) continuousOn_const
  simp_rw [e] at hh
  exact hh

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
