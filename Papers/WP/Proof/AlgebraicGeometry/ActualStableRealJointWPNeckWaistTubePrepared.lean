import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeLog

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

structure PhaseData (p : K.PhasePatch i) (δ : ℝ) where
  primary : I₁
  based : BasedWaist T.pants primary 0 t.succ
  mem : primary ∈ T.slots
  small : ∀ n ∈ T.support, cuff T.pants primary n < turnRadius
  listing : ∀ n ∈ T.support, ∀ w : Outside.curves (P₁) 0 t.succ,
    Outside.distance n w.val < δ →
      ∃ q ∈ T.slots, q ≠ primary ∧ Outside.project (T.pants.axis q).deck = w.val
  inside : ∀ n ∈ T.window, ∀ u, T.maps n u ∈ p.domain
  logarithm : X₁ → (A) → ℂ
  valid : ∀ n ∈ T.window, T.LogAt p primary logarithm n

theorem prepare_phase (hK : ActualReflection h₁ K.J) (p : K.PhasePatch i) {δ : ℝ}
    (j : I₁) (hj : j ∈ T.slots) (hb : BasedWaist T.pants j 0 t.succ)
    (hs : ∀ n ∈ T.support, cuff T.pants j n < turnRadius)
    (hL : ∀ n ∈ T.support, ∀ w : Outside.curves (P₁) 0 t.succ,
      Outside.distance n w.val < δ →
      ∃ q ∈ T.slots, q ≠ j ∧ Outside.project (T.pants.axis q).deck = w.val)
    (hd : ∀ n ∈ T.window, ∀ u, T.maps n u ∈ p.domain)
    (hw : ∀ q ∈ T.slots, ZeroWinding (fun r => T.residual p j T.marked (waistShift q r 0))) :
    ∃ T' : WaistTube K i, T'.display T'.marked = T.display T.marked ∧
      Nonempty (T'.PhaseData p δ) := by
  obtain ⟨H, hH⟩ := T.residual_log hK p j hd hw
  obtain ⟨U, hU, ho, hx⟩ := _root_.mem_nhds_iff.mp
    (hH.and ((T.isOpen.eventually_mem T.marked_mem).and T.bump.center))
  obtain ⟨w⟩ := marked_bump hr T.frame T.marked U (ho.mem_nhds hx)
  let B : WaistTube K i := { T with
    window := U
    isOpen := ho
    bump := w
    regular := fun n hn => T.regular n (hU hn).2.1
    periodic := fun n hn => T.periodic n (hU hn).2.1
    active := fun n hn => T.active n (hU hn).2.1
    reads := fun n hn => T.reads n (hU hn).2.1 }
  have hsub : tsupport w.weight ⊆ tsupport T.bump.weight := by
    intro n hn
    apply subset_tsupport
    change T.bump.weight n ≠ 0
    rw [(hU (w.inside hn)).2.2]
    exact one_ne_zero
  have hsub' : B.support ⊆ T.support := by
    intro n hn
    obtain ⟨⟨v, hv, he⟩, hv'⟩ := hn
    exact ⟨⟨v, ⟨hsub hv.1, hv.2⟩, he⟩, hsub hv'⟩
  exact ⟨B, rfl, ⟨⟨j, hb, hj, fun n hn => hs n (hsub' hn), fun n hn => hL n (hsub' hn),
    fun n hn => hd n (hU hn).2.1, H, fun _ hn => (hU hn).1⟩⟩⟩

end WaistTube

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
