import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubePrepared
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistPhaseOffset
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistLatticeSelected

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

open Physical.Boundary Physical.SmoothCurves Physical.Weak
open WP.V5.Local.WeilPetersson
variable {hr} {t} {a : ℝ} (K : MeasuredCut hr t a)
local notation "A" => Fin d₀ → ℝ
local notation "E" => RealModel d₀
local notation "π₁" => forgetMarking (P₁) 0
local notation "J" l:max => Cutoff.target (FiniteCover.piece (H₀) l)
local notation "σ" i:max => OpenLineSection.coord (sectionAt hr t) i
local notation "N" => Fin (Exists.choose (Drop.finite hr))
local notation "Y" i:max x:max => Pieces.curve (Q) i (c₁ x)
open Physical.Holonomy
namespace WaistTube
variable {K} {i : Index (families (stable_succ hr))} (T : WaistTube K i)

local notation "M₀" => motion hr T.frame T.slots T.marked
local notation "R₀" => slice hr T.frame T.slots T.marked
local notation "Z₀" => tubePoint hr T.frame T.slots T.marked T.period

namespace PhaseData
variable {T} {p : K.PhasePatch i} {δ : ℝ} (P : T.PhaseData p δ)
local notation "L₀" => P.logarithm

include P in
theorem aligned : T.Aligned δ :=
  ⟨P.primary, P.mem, P.based, P.small, P.listing⟩

def offset (n : X₁) : ℝ :=
  (L₀ (R₀ n) 0 - L₀ (R₀ n) (M₀ n)).im / (2 * Real.pi)

def shift (m : E → X₁) (y : E) : ℝ := p.shift y + P.offset (m y)

theorem offset_tag (n : X₁) (hn : R₀ n ∈ T.window) : P.offset (Z₀ n) = P.offset n := by
  obtain ⟨hv, hw⟩ := tubePoint_read hr T.frame T.slots T.nodup T.marked T.period n
  unfold offset
  rw [hv, hw]
  let z := fun j => -⌊M₀ n j / T.period⌋
  have h : (fun j => deckReduce T.period (M₀ n j)) =
      M₀ n + fun j => T.period * (z j : ℝ) := by
    funext j
    simp [deckReduce, z, sub_eq_add_neg]
  have hz (q) (hq : q ∉ T.slots) : z q = 0 := by simp [z, motion, hq]
  rw [h, lattice_selected T.slots (P.valid _ hn).2 _ z hz]

theorem shift_phase (n : X₁) (hn : R₀ n ∈ T.window) :
    unitPhase ((sectionAt hr t).coord i (T.display n)) (p.shift (T.display n) + P.offset n) =
      unitPhase (Complex.exp (L₀ (R₀ n) 0)) 0 * wave (M₀ n P.primary) := by
  have hx := (T.display_read n hn).1
  have hp := p.phase (T.display n) (P.inside _ hn (M₀ n)) hx
  apply phase_offset (section_nonzero hr t i hx.1 hx.2.2)
  rw [hp.2.2.1]
  exact ((P.valid _ hn).1 _).2

end PhaseData

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
