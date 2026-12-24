import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCorrectionMajorant

/-! Compare the angular term of the level integral on the whole physical annulus. -/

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


open _root_.AlgebraicGeometry
local notation "A₀" => domains hr₁
local notation "c₁" => complexify d₀
local notation "F₀" => forget hr

local notation "b₀" => Fin (Exists.choose (finite hr))
local notation "i₀" b:max => Cutoff.target (FiniteCover.piece V₀ b)
local notation "Y₁" i:max x:max =>
  Pieces.curve (domains hr) (Projection.onIndex F₀ i) (Projection.onChart F₀ i (c₁ x))

local notation "Vd" => Model d₀
local notation "N₁" => BorderedWP.Moduli (P₁) 0
local notation "Raw" => BorderedWP.MarkedRepresentation (P₁) 0
local notation "Y₂" i:max y:max => Pieces.curve (domains hr₁) i y
local notation "T₁" t:max => pairTurn hr₁ 0 (Fin.succ t)
open Cycles Function

local notation "Dom" i:max => LocalChart.domain (FramedChart.coordinates (source hr i))
local notation "c₂" => ContinuousLinearEquiv.symm c₁

open _root_.CategoryTheory
local notation "Qd" => source hr

variable {i j : Index (families (stable_succ hr))} {x : RealModel (WP.dimension g (n + 1))}




open Physical.Weak.Annuli
local notation "ρ₀" => Collision.Weight.squared (W₀ t) (sectionAt hr t)


variable (S : K.PatchList) (k : ℕ) (ε : ℝ)

theorem on_layer (j m : ℕ) (l : b₀) {f : V → ℝ}
    (hf : K.coversLayers l (K.logError S k ε l) f)
    {B : ℝ} (hp : 0 ≤ B) (hB : ∀ x, ‖fderiv ℝ Real.smoothTransition x‖ ≤ B) :
    ∀ᵐ y, Annuli.step m * ‖K.errorMass S k ε j m l y‖ ≤
      2 * B * (layer (K.coreRadius (i₀ l)) m).indicator (fun z => ‖f z‖) y := by
  classical
  let U := layer (K.coreRadius (i₀ l)) m
  let F := U.piecewise f (K.logError S k ε l)
  have hh : K.logEnvelope S k ε l F := by
    filter_upwards [small_full hr l] with y hy
    by_cases hm : y ∈ U
    · rw [show F y = f y from by simp [F,hm]]
      by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
      · simp only [logError,differenceAt,hw,zero_mul,norm_zero]
        exact norm_nonneg _
      exact (hf y ⟨K.in_core hw hm,(hy hw).2⟩).trans (le_abs_self _)
    rw [show F y = K.logError S k ε l y from by simp [F,hm]]
  filter_upwards [K.pointwise_error S k ε j m l hh hp hB] with y hy
  by_cases hm : y ∈ U
  · rw [Set.indicator_of_mem hm] at hy ⊢
    rwa [show F y = f y from by simp [F,hm]] at hy
  rw [Set.indicator_of_notMem hm] at hy ⊢
  exact hy

theorem integrate_layer (j m : ℕ)
    (hi : ∀ l, Integrable (K.errorMass S k ε j m l))
    {f : b₀ → V → ℝ} (hf : ∀ l, Integrable (f l))
    (hu : ∀ l, K.coversLayers l (K.logError S k ε l) (f l))
    {B : ℝ} (hp : 0 ≤ B) (hB : ∀ x, ‖fderiv ℝ Real.smoothTransition x‖ ≤ B) :
    Annuli.step m * ‖K.fluxError S k ε (radius m) j‖ ≤ K.layerBound B f m := by
  have hs := (step_positive m).le
  unfold fluxError layerBound
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hs).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm
    (K.errorMass S k ε j m l)) hs).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_mono_ae ((hi l).norm.const_mul _)
    (((hf l).norm.indicator (K.radius_meas (i₀ l) measurableSet_Ioo)).const_mul _)
    (K.on_layer S k ε j m l (hu l) hp hB)


end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
