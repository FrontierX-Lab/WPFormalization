import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeWave
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistSlotZero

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

theorem residual_winding {K : MeasuredCut hr t a} (hK : ActualReflection h₁ K.J) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (l : N) (T : WaistTube K (J l)) (p : K.PhasePatch (J l))
      (j : I₁), BasedWaist T.pants j 0 t.succ → j ∈ T.slots →
      cuff T.pants j T.marked < turnRadius → (∀ q ∈ T.slots, cuff T.pants q T.marked < ε) →
      c₁ (T.display T.marked) ∈ ((H₀).piece l).support →
      (∀ u, T.maps T.marked u ∈ p.domain) → ∀ q ∈ T.slots,
        ZeroWinding (fun r => T.residual p j T.marked (waistShift q r 0)) := by
  obtain ⟨ε, hε, h⟩ := stackSlot_zero K hK
  refine ⟨ε, hε, ?_⟩
  intro l T p j hj hj' hl hs hc hd q hq
  by_cases h' : j = q
  · subst q
    exact T.residual_primary p j hj hj' hl hd
  have hh (u) := T.reads _ T.marked_mem u
  have hp (u) := p.phase _ (hd u) (hh u).1
  have hb : Continuous (T.maps T.marked) := continuous_iff_continuousAt.mpr fun u =>
    (T.regular _ T.marked_mem u).comp (f := fun v => (T.marked, v))
      (continuousAt_const.prodMk_nhds continuousAt_id)
  have hB : Continuous (p.shift ∘ T.maps T.marked) :=
    continuous_iff_continuousAt.mpr fun u => (hp u).2.1.comp hb.continuousAt
  rw [← T.center_display] at hc
  have hw := h l T.pants T.frame j hj T.slots T.nodup T.marked hs
    _ p.shift p.unit hc hb hB
    (fun u => ⟨(hh u).1, (hh u).2.1, (hp u).2.2.1⟩) q hq h' T.period T.positive
      (T.periodic _ T.marked_mem q)
  simpa [residual, waistShift, h', wave] using hw

theorem residual_smooth (p : K.PhasePatch i) (j : I₁) {m : E → X₁} {x : E}
    (hm : Represented m x) (hw : m x ∈ T.window)
    (hd : ∀ n ∈ T.window, ∀ u, T.maps n u ∈ p.domain) (v : A) :
    ContDiffAt ℝ 1 (uncurry (fun y => T.residual p j (m y))) (x, v) ∧
      T.residual p j (m x) v ≠ 0 := by
  have h := T.reads _ hw v
  have hp := p.phase _ (hd _ hw v) h.1
  let f := fun z : E × (A) => T.maps (m z.1) z.2
  have hc : ContinuousAt f (x, v) := by
    have he : ContinuousAt (fun z : E × (A) => (m z.1, z.2)) (x, v) :=
      (hm.continuous.comp (x := (x, v)) continuousAt_fst).prodMk_nhds continuousAt_snd
    have hh : Tendsto (fun z : E × (A) => (m z.1, z.2)) (𝓝 (x,v)) (𝓝 (m x,v)) := he
    exact (T.regular (m x) hw v).tendsto.comp hh
  have hu : ContDiffAt ℝ 1 (p.unit ∘ f) (x, v) := by
    apply hp.2.2.2.2.1 f rfl hc _ (waistStack_plot T.frame T.slots hm v)
    filter_upwards [(continuous_fst.tendsto (x, v)).eventually
      (hm.continuous.eventually (T.isOpen.eventually_mem hw))] with z hz
    exact (T.reads _ hz _).2.1.symm
  have hn : p.unit (T.maps (m x) v) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hp.2.2.2.2.2.1]
    exact one_ne_zero
  refine ⟨?_, div_ne_zero hn (wave_ne _)⟩
  have hv : ContDiffAt ℝ 1 (fun z : E × (A) => -(z.2 j)) (x, v) := by fun_prop
  have hd' : ContDiffAt ℝ 1 (fun z : E × (A) => wave (-(z.2 j))) (x, v) :=
    wave_regular.contDiffAt.comp _ hv
  apply (hu.mul hd').congr_of_eventuallyEq
  filter_upwards with z
  change p.unit (f z) / wave (z.2 j) = p.unit (f z) * wave (-(z.2 j))
  rw [div_eq_mul_inv, wave, wave, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
