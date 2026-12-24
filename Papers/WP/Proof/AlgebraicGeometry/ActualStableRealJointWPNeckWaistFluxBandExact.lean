import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistFluxBandShell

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

def Confined (k : ℕ) (q : Pₛ) : Prop :=
  ∀ (i : J₀) (y : V), y ∈ K.strip i → q.angle i y = 0 ∧ q.bend i y = 0 ∨
    K.moment i y < a / 8 ∧ fderiv ℝ (K.barrier k i) y = 0

theorem band_shell_change (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (k : ℕ) {s : ℝ} (hs : 0 < s) (hu : s ≤ a / 8)
    (q : Pₛ) (hq : K.LocalChange q) (hc : K.Confined k q) :
    Vanishing (fun l x => K.bandShell k s (K.physicalPhase.add q) l x -
      K.bandShell k s K.physicalPhase l x) := by
  let R := innerTest k hs hu
  have he (l : b₀) (y : V) :
      K.angularMass R (K.physicalPhase.add q) l y - K.angularMass R K.physicalPhase l y =
        K.bandShell k s (K.physicalPhase.add q) l y - K.bandShell k s K.physicalPhase l y := by
    by_cases hy : y ∈ K.strip (i₀ l)
    · rcases hc _ _ hy with ⟨h, h'⟩ | ⟨hm, hz⟩
      · simp only [angularMass, bandShell, Set.indicator_of_mem hy, AngleField.add,
          Pi.add_apply, h, h', add_zero, sub_self]
      exact congrArg₂ (· - ·) (K.band_shell_eq k hs hu _ l y hy hm hz)
        (K.band_shell_eq k hs hu _ l y hy hm hz)
    have hh (p : Pₛ) : K.angularMass R p l y = 0 := by
      by_cases hw : (W₁).weight l y = 0
      · rw [angularMass, hw, zero_mul]
      have hx : y ∈ (Y₀).chart (i₀ l) := (W₁).inside l (subset_tsupport _ hw)
      rw [angularMass, (K.ring_off hK hT R.k R.positive R.left R.right hx hy).fderiv_eq,
        fderiv_zero, Pi.zero_apply, flux_zero, mul_zero]
    simp only [hh, bandShell, Set.indicator_of_notMem hy, sub_self]
  simpa only [he] using K.angular_change R hK hT q hq

theorem band_shell_exact (hK : ActualReflection hr₁ K.J) (hT : K.atlas.Transverse hr₁)
    (k : ℕ) {s : ℝ} (hs : 0 < s) (hu : 2 * s < a / 4)
    (q : Pₛ) (hq : K.LocalChange q) (hc : K.Confined k q) :
    (∀ l, Integrable (K.bandShell k s (K.physicalPhase.add q) l)) ∧
    (∑ l, ∫ x, K.bandShell k s (K.physicalPhase.add q) l x) = K.sectionIntegral k := by
  obtain ⟨hi, he⟩ := K.test_ring hK hT k hs hu
  obtain ⟨hi', he'⟩ := K.band_shell_change hK hT k hs (by linarith) q hq hc
  have ho (l : b₀) : Integrable (K.bandShell k s K.physicalPhase l) := by
    simp_rw [show K.bandShell k s K.physicalPhase l =
      fun y => a * K.ringDensity k s l y from funext (K.original_shell k s l)]
    exact (hi l).const_mul a
  have hp (l : b₀) : Integrable (K.bandShell k s (K.physicalPhase.add q) l) := by
    convert! (hi' l).add (ho l) using 1
    funext y
    exact (sub_add_cancel _ _).symm
  refine ⟨hp, ?_⟩
  simp only [fun l => integral_sub (hp l) (ho l), Finset.sum_sub_distrib] at he'
  rw [sub_eq_zero.mp he', ← he, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by
    simp_rw [K.original_shell, integral_const_mul]

end MeasuredCut
end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
