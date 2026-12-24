import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeOffset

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

theorem log_regular {x : E} {m : E → X₁} (hm : Represented m x)
    (hn : m x ∈ T.window) (u : E → (A)) (hu : ContDiffAt ℝ 1 u x) :
    ContDiffAt ℝ 1 (fun y => L₀ (m y) (u y)) x := by
  apply waist_log_regular
  · have h : Tendsto (fun y => (m y, u y)) (𝓝 x) (𝓝 (m x, u x)) :=
      hm.continuous.prodMk_nhds hu.continuousAt
    exact ((P.valid _ hn).1 _).1.tendsto.comp h
  apply (((T.residual_smooth p P.primary hm hn P.inside (u x)).1).comp
    (f := fun y => (y, u y)) x (contDiffAt_id.prodMk hu)).congr_of_eventuallyEq
  filter_upwards [hm.continuous.eventually (T.isOpen.eventually_mem hn)] with y hy
  exact ((P.valid _ hy).1 _).2

theorem offset_regular {x : E} {m : E → X₁} (hm : Represented m x)
    (hn : R₀ (m x) ∈ T.window) : ContDiffAt ℝ 1 (P.offset ∘ m) x := by
  have hs := slice_represented hr T.frame T.slots T.marked hm
  have h₀ := P.log_regular hs hn (fun _ => 0) contDiffAt_const
  have hv := P.log_regular hs hn (M₀ ∘ m) (motion_regular hr T.frame T.slots T.marked hm)
  exact (Complex.imCLM.contDiff.contDiffAt.comp x (h₀.sub hv)).div_const _

theorem shift_regular {x : E} {m : E → X₁} {n : X₁} (h : T.IsBranch x n m) :
    ContDiffAt ℝ 1 (P.shift m) x := by
  have he := h.2.2.self_of_nhds
  have hu := T.display_read _ he.1
  have hx : x ∈ interior hr i := he.2.1 ▸ hu.1
  have hd : x ∈ p.domain := he.2.1 ▸ P.inside _ he.1 (M₀ (m x))
  have hb := K.phase_correction (v := p.weight) (w := p.unit) (b := p.orbit)
    (U := p.outer) i hx (by
      filter_upwards [p.isOpen.eventually_mem hd, (interior_open hr i).eventually_mem hx]
        with y hy' hx' using p.phase y hy' hx')
  exact hb.add (P.offset_regular h.2.1 he.1)

theorem phase_regular {x : E} {m : E → X₁} {n : X₁} (h : T.IsBranch x n m)
    (hx : x ∈ interior hr i) :
    ContDiffAt ℝ 1 (fun y => unitPhase ((sectionAt hr t).coord i y) (P.shift m y)) x := by
  let z := (sectionAt hr t).coord i
  have hn := section_nonzero hr t i hx.1 hx.2.2
  have hz : ContDiffAt ℝ 1 z x := (((sectionAt hr t).smooth i).contDiffAt
    (((Y₀).chartOpen i).mem_nhds hx.1)).of_le (by simp)
  have hc : ContDiffAt ℝ 1 (fun y => (‖z y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (hz.norm ℝ hn)
  have h' := (Complex.ofRealCLM.contDiff.contDiffAt.comp x (P.shift_regular h))
  simp only [unitPhase, div_eq_mul_inv]
  exact (hz.mul (hc.inv (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)))).mul
    (h'.mul contDiffAt_const).cexp

end PhaseData

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
