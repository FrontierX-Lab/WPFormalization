import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeGaugePowerExact

/-! Remove derivatives of the global phase shift in the actual annular mass. -/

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


variable (S : K.PatchList)

open Physical.Weak.RingFlux

def powerAngle (k : ℕ) (i : J₀) (x : V) :=
  K.innerAngle S k i x - Weak.df (K.annularShift S k i) x

def powerPhysical (k : ℕ) (δ : ℝ) (l : C) (y : V) :=
  let i := i₀ l
  let Q := K.N.metrics.curvature 0 i y
  let T := K.innerBend S k i y
  let ξ := fderiv ℝ (K.radialCut δ i) y
  let m := K.moment i y
  ((V₀).normalized S₀ l).realWeight y *
    (bendLinear (Q - m • T) (K.powerAngle S k i y) ξ T +
      K.annularShift S k i y * shiftSlope Q T (Weak.df (K.moment i) y) ξ m)

def powerDifference (k : ℕ) (ε δ : ℝ) (l : C) (y : V) :=
  K.powerPhysical S k δ l y - K.capSquareRing ε δ l y

theorem power_physical_ae (hS : K.FullBand S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k (l : C),
      (fun y => K.radialBend S k δ l y - K.powerPhysical S k δ l y) =ᵐ[volume]
        K.powerExact S k δ l := by
  obtain ⟨r,hp,hc⟩ := hS.2
  have ha := K.positive
  have hb : 0 < min r (a / 4) := by positivity
  filter_upwards [K.radial_active hb (min_le_right _ _)] with δ hd k l
  filter_upwards [small_full hr l] with y hy
  unfold radialBend powerPhysical powerExact powerCoeff
  dsimp only
  by_cases hw : ((V₀).normalized S₀ l).realWeight y = 0
  · simp only [hw, zero_mul, mul_zero, sub_zero, Finset.sum_const_zero]
  have hi := hy hw
  by_cases h : fderiv ℝ (K.radialCut δ (i₀ l)) y = 0
  · simp only [h, ← bendCoeff_one, shiftSlope, bendCoeff_normal_zero, mul_zero, add_zero,
      sub_zero, Finset.sum_const_zero]
  obtain ⟨hu, hs⟩ := hc _ _ hi (lt_min_iff.mp (hd _ _ hi h)).1
  have hm := (K.strip_smooth _ hs).differentiableAt one_ne_zero
  have hg : DifferentiableAt ℝ (K.annularShift S k (i₀ l)) y :=
    (((K.shield_regular (shieldSize_bounds k).1
      ((shieldSize_bounds k).2.trans (by norm_num)) _ hi).1.mul
        (K.globalShift_smooth S hu)).differentiableAt one_ne_zero)
  rw [← mul_sub, powerAngle, bendLinear_remove_product _ _ _ _ hm hg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem masked_congr_ae {F G : C → V → ℝ} {w : ℝ}
    (hF : K.masked F w) (h : ∀ l, F l =ᵐ[volume] G l) : K.masked G w := by
  have he (j : ℕ) (l : C) :
      (fun y => K.barrier j (i₀ l) y * F l y) =ᵐ[volume]
        fun y => K.barrier j (i₀ l) y * G l y := by
    filter_upwards [h l] with y hy using congrArg (K.barrier j (i₀ l) y * ·) hy
  refine ⟨hF.1.mono fun j hj l => (hj l).congr (he j l), hF.2.congr' ?_⟩
  exact Eventually.of_forall fun j => Finset.sum_congr rfl fun l _ =>
    integral_congr_ae (he j l)

theorem power_removed (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (hS : K.FullBand S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k ε, K.masked (fun l y =>
      K.ringDifference S k ε δ l y - K.powerDifference S k ε δ l y) 0 := by
  filter_upwards [K.power_exact_masked S hK hT hS, K.power_physical_ae S hS] with δ hd hv k ε
  refine K.masked_congr_ae (hd k) fun l => ?_
  simp only [ringDifference, powerDifference, sub_sub_sub_cancel_right]
  exact (hv k l).symm

theorem power_difference_masked (hK : ActualReflection hr₁ K.J)
    (hT : K.atlas.Transverse hr₁) (hS : K.FullBand S) (hs : K.sharedRead S)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k, K.masked (K.powerDifference S k ε δ)
      (volumeCoeff hr t a 1 - K.capSquareRingIntegral ε δ) := by
  filter_upwards [K.ring_difference S hs he, K.power_removed S hK hT hS] with δ hd hv k
  simpa only [sub_sub_cancel, sub_zero] using K.masked_sub (hd k) (hv k ε)

end MeasuredCut

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
