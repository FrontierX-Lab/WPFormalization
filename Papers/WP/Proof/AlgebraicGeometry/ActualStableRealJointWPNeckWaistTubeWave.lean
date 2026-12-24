import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeLocal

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

theorem tube_unit_wave (p : K.PhasePatch i) (j : I₁)
    (hj : BasedWaist T.pants j 0 t.succ) (hj' : j ∈ T.slots)
    (hl : cuff T.pants j T.marked < turnRadius) (hd : ∀ u, T.maps T.marked u ∈ p.domain)
    (r : ℝ) : p.unit (T.maps T.marked (waistShift j r 0)) =
      p.unit (T.maps T.marked 0) * wave r := by
  have hw : T.marked ∈ T.window :=
    T.bump.inside (subset_tsupport _ (show T.bump.weight T.marked ≠ 0 by
      rw [T.bump.center.self_of_nhds]; exact one_ne_zero))
  let b := T.maps T.marked
  have hb : Continuous b := continuous_iff_continuousAt.mpr fun u =>
    (T.regular _ hw u).comp (f := fun v => (T.marked, v)) (continuousAt_const.prodMk_nhds
      continuousAt_id)
  have he (u) := T.reads _ hw u
  have h := p.phase (b 0) (hd 0) (he 0).1
  let c := fun s => b (waistShift j s 0)
  have hc : Continuous c := hb.comp
    ((waistShift_regular j).continuous.comp (continuous_const.prodMk continuous_id))
  have hv := h.2.2.2.2.2.2.2
  have hq : c r = p.orbit (b 0) r := by
    apply K.patch_unique i c (p.orbit (b 0)) hc hv.1
    · intro s
      have hm := he (waistShift j s 0)
      have hm₀ := (he 0).2.1
      rw [waistStack_zero] at hm₀
      refine ⟨hm.1, (hv.2 s).2.2.1, ?_, hm.2.2⟩
      have hπ := (hv.2 s).2.2.2.1 _ hm₀.symm
      rw [pairTurn_eq h₁ K.stable T.frame hj _ hl] at hπ
      exact hm.2.1.trans ((congrArg (π₁)
        (waistStack_single hr T.frame T.slots T.nodup _ j hj' s)).trans hπ)
    simp [c, waistShift, h.2.2.2.2.2.2.1]
  exact (congrArg p.unit hq).trans (hv.2 r).2.2.2.2.2.1

theorem marked_mem : T.marked ∈ T.window :=
  T.bump.inside (subset_tsupport _ (show T.bump.weight T.marked ≠ 0 by
    rw [T.bump.center.self_of_nhds]; exact one_ne_zero))

def residual (p : K.PhasePatch i) (j : I₁) (m : X₁) (v : A) : ℂ :=
  p.unit (T.maps m v) / wave (v j)

theorem residual_period (p : K.PhasePatch i) (j : I₁) (m : X₁) (hm : m ∈ T.window)
    (q : I₁) (u : A) :
    T.residual p j m (waistShift q T.period u) = T.residual p j m u := by
  unfold residual
  rw [T.periodic _ hm]
  by_cases hj : j = q
  · subst q
    simp only [waistShift, Pi.add_apply, Pi.single_eq_same, wave_period T.period (u j)]
  simp [waistShift, hj]

theorem residual_primary (p : K.PhasePatch i) (j : I₁)
    (hj : BasedWaist T.pants j 0 t.succ) (hj' : j ∈ T.slots)
    (hl : cuff T.pants j T.marked < turnRadius) (hd : ∀ u, T.maps T.marked u ∈ p.domain) :
    ZeroWinding (fun r => T.residual p j T.marked (waistShift j r 0)) := by
  have h := p.phase _ (hd 0) (T.reads _ T.marked_mem 0).1
  have hn : p.unit (T.maps T.marked 0) ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [h.2.2.2.2.2.1]
    exact one_ne_zero
  refine ⟨fun _ => Complex.log (p.unit (T.maps T.marked 0)), 1, continuous_const, Nat.one_pos, ?_,
    fun _ => rfl⟩
  intro r
  dsimp only
  rw [Complex.exp_log hn, residual, T.tube_unit_wave p j hj hj' hl hd]
  simp [waistShift, wave_ne]

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
