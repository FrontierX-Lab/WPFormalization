import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxBand

/-! Invariant tests on an annulus bounded by two positive moment levels. -/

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


open RingFlux
local notation "W₁" => FiniteCover.tracePartition S₀ V₀
local notation "Cₛ" => TestField (Y₀) K.strip
local notation "Pₛ" => AngleField (Y₀) K.strip

def innerTest (k : ℕ) {s : ℝ} (hs : 0 < s) (hu : s ≤ a / 8) : BandTest a where
  k := k
  f z := rise s z - rise (a / 8) z
  lo := s
  positive := hs
  smooth := (rise_smooth s).sub (rise_smooth _)
  left z h := by rw [rise_left hs h, rise_left (hs.trans_le hu) (h.trans hu), sub_self]
  right z h := by
    rw [rise_right hs (by linarith), rise_right (hs.trans_le hu) (by linarith), sub_self]

def bandShell (k : ℕ) (s : ℝ) (p : Pₛ) (l : b₀) (x : V) :=
  deriv (rise s) (K.momentAt l x) * (K.strip (i₀ l)).indicator
    (fun y => (W₁).weight l y * K.barrier k (i₀ l) y *
      flux ((Ω₁ (i₀ l) y) - K.momentAt l y • p.bend (i₀ l) y)
        (a • p.bend (i₀ l) y) (a • p.angle (i₀ l) y)
        (fderiv ℝ (K.moment (i₀ l)) y)) x

theorem original_shell (k : ℕ) (s : ℝ) (l : b₀) (y : V) :
    K.bandShell k s K.physicalPhase l y = a * K.ringDensity k s l y := by
  have he : (W₁).chart l = i₀ l := rfl
  unfold bandShell ringDensity densityAt sectionMass stripWeight
  rw [he]
  by_cases hy : y ∈ K.strip (i₀ l)
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, atLevel, frozen, frozen,
      self_flux, flux_angle_smul]
    change _ = a * (deriv (rise s) (K.momentAt l y) * ((W₁).weight l y *
      K.barrier k (i₀ l) y * flux ((Ω₁ (i₀ l) y) - K.momentAt l y •
        K.physicalPhase.bend (i₀ l) y) (a • K.physicalPhase.bend (i₀ l) y)
        (K.physicalPhase.angle (i₀ l) y) (fderiv ℝ (K.moment (i₀ l)) y)))
    ring
  rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero, mul_zero]

theorem band_shell_eq (k : ℕ) {s : ℝ} (hs : 0 < s) (hu : s ≤ a / 8) (p : Pₛ)
    (l : b₀) (y : V) (hy : y ∈ K.strip (i₀ l)) (hm : K.momentAt l y < a / 8)
    (hz : fderiv ℝ (K.barrier k (i₀ l)) y = 0) :
    K.angularMass (innerTest k hs hu) p l y = K.bandShell k s p l y := by
  let R := innerTest k hs hu
  have hd : deriv R.f (K.momentAt l y) = deriv (rise s) (K.momentAt l y) := by
    unfold R innerTest
    dsimp only
    rw [deriv_fun_sub ((rise_smooth _).differentiable one_ne_zero _)
      ((rise_smooth _).differentiable one_ne_zero _),
      rise_first (hs.trans_le hu) hm.le, sub_zero]
  let Q := (Ω₁ (i₀ l) y) - K.momentAt l y • p.bend (i₀ l) y
  let B := a • p.bend (i₀ l) y
  let η := a • p.angle (i₀ l) y
  have hb : ContDiffAt ℝ 1 (K.barrier k (i₀ l)) y :=
    (K.shield_regular (shieldSize_bounds k).1
      ((shieldSize_bounds k).2.trans (by norm_num)) _ hy.1).1
  have he := level_rule ((K.strip_open _).mem_nhds hy) (K.strip_smooth _ hy) hb R.smooth
    Q (Q + B) η (by rw [hz, boundaryFlux, flux_zero])
  rw [boundaryFlux, boundaryFlux, add_sub_cancel_left] at he
  change flux Q B η (fderiv ℝ (K.ringTest k R.f (i₀ l)) y) =
    deriv R.f (K.momentAt l y) * _ * _ at he
  rw [hd] at he
  unfold bandShell
  rw [Set.indicator_of_mem hy]
  change (W₁).weight l y * flux Q B η (fderiv ℝ (K.ringTest k R.f (i₀ l)) y) =
    _ * (_ * _ * flux Q B η _)
  rw [he]
  ring

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
