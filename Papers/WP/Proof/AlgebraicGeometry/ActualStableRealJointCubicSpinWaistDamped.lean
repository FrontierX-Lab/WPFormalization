import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleRateScale
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckRateMoment
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutAngleCoreSpin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLogDampedPole
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicSpinPole

/-! The moment absorbs the angular pole in the integrable annular energy. -/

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



private theorem waist_damped_sum {m T C D : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1)
    (a : ℂ) (b : ℝ) (ha : (m * ‖a‖) ^ 2 ≤ C * T) (hb : ‖b‖ ^ 2 ≤ D * T) :
    (m * ‖a.im / (2 * Real.pi) - b‖) ^ 2 ≤ 2 * (C + D) * T := by
  have hp : ‖a.im / (2 * Real.pi)‖ ≤ ‖a‖ := by
    rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),Real.norm_eq_abs]
    exact (div_le_self (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans
      (Complex.abs_im_le_norm a)
  have hs : m * ‖a.im / (2 * Real.pi) - b‖ ≤ m * ‖a‖ + ‖b‖ := by
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hm.1).trans ?_
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_left hp hm.1)
      (mul_le_of_le_one_left (norm_nonneg _) hm.2)
  refine (pow_le_pow_left₀ (mul_nonneg hm.1 (norm_nonneg _)) hs 2).trans ?_
  nlinarith only [ha,hb,sq_nonneg (m * ‖a‖ - ‖b‖)]

set_option maxHeartbeats 900000 in
-- Compare the angular connection with the damped logarithmic pole on both real axes.
theorem waist_angular_energy (hN : GoodPotential hr₁ K.N) (ε : ℝ)
    (hx : x ∈ (Y₀).chart i) (hz : (sectionAt hr t).coord i x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, y ∈ interior hr i → K.coreRadius i y ≤ 1 →
      ∀ u : V, (K.moment i y * ‖collisionAngular hr t ε i y ![u]‖) ^ 2 ≤
        C * spinEnergy K.N i (K.coreRadius i) y u := by
  let w := (W₀ t).value i
  let g := fun z => Real.log (w z)
  let f := (forget hr).density i t
  let B := ‖fderiv ℝ g x‖ + 1
  let D := ‖K.orbitConnection ε i x‖ + 1
  let R := 2 + 64 * Real.pi ^ 4
  have hw : ContDiffAt ℝ ∞ w x :=
    ((W₀ t).smooth i).contDiffAt (((Y₀).chartOpen i).mem_nhds hx)
  have hlog : ContDiffAt ℝ ∞ g x := hw.log ((W₀ t).positive i x hx).ne'
  have hc := (K.orbitConnection_smooth ε i).continuousOn.continuousAt
    (((Y₀).chartOpen i).mem_nhds hx)
  refine ⟨2 * (B ^ 2 + R ^ 2 + D ^ 2),by positivity,?_⟩
  filter_upwards [K.rate_near hx hz,(hlog.continuousAt_fderiv (by simp)).norm.eventually
    (gt_mem_nhds (show ‖fderiv ℝ g x‖ < B from lt_add_one _)),
    hc.norm.eventually (gt_mem_nhds (show ‖K.orbitConnection ε i x‖ < D from lt_add_one _))]
    with y hr' hB hD
  intro hy hu u
  have hy' : y ∈ smoothOpen hr₁ i := ⟨((select hr).choose i).inside hy.1,hy.2.2⟩
  have he : K.coreRadius i =ᶠ[𝓝 y] squareWeight f w := K.core_germ hy.1
  have hm : K.moment i y ∈ Set.Icc (0 : ℝ) 1 := pairMoment_bounds 0 t.succ (K.projection i y)
  have hr₀ : K.moment i y * scale (K.coreRadius i y) ≤ R := by
    rw [(K.core_germ hy.1).eq_of_nhds] at hu ⊢
    exact hr' hy hu
  have hn := section_nonzero hr t i hy.1 hy.2.2
  have ha := (forget hr).analytic_density i t (complexify d₀ y) hy.1
  have hwy : ContDiffAt ℝ ∞ w y :=
    ((W₀ t).smooth i).contDiffAt (((Y₀).chartOpen i).mem_nhds hy.1)
  have hh := energy_control hy' (hN.1 _ _ hy') (K.coreRadius i)
  have H := damped_pole ha hn hwy ((W₀ t).positive i y hy.1) he hu u hm hr₀ hB.le
    ((hh.1 u).trans (le_max_left ..)) ((hh.2.1 u).trans (le_max_left ..))
    ((hh.1 _).trans (le_max_right ..)) ((hh.2.1 _).trans (le_max_right ..))
  rw [collisionAngular,Collision.Weight.angle_apply _ _ hy.1 hn,← K.orbitConnection_apply]
  refine waist_damped_sum hm _ _ H ?_
  have hb := ((K.orbitConnection ε i y).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right hD.le (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left ((hh.1 u).trans (le_max_left ..)) (sq_nonneg _)

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
