import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeSpeed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeShorts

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
set_option maxHeartbeats 1400000 in
-- The same compact slice controls all sheets of the marked torus and their short lists.
theorem assemble_tube (hK : ActualReflection h₁ K.J) (i : J₀) {x : E}
    (hx : x ∈ interior hr i) {m : E → X₁} (hm : Represented m x)
    (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y))
    {D : ReferencePants (R₁) (P₁) g} (F : ClassicalFNCoordinates D 0)
    (j : I₁) (hj : BasedWaist D j 0 t.succ) (hl : cuff D j (m x) < turnRadius)
    (S : List I₁) (hS : S.Nodup) (hj' : j ∈ S)
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1 / 2)
    (hs : ∀ q ∈ S, cuff D q (m x) < d)
    (hL : ∀ w : Outside.curves (P₁) 0 t.succ, Outside.distance (m x) w.val < d →
      ∃ q ∈ S, q ≠ j ∧ Outside.project (D.axis q).deck = w.val)
    {b : E → (A) → E} (hc : Continuous (uncurry b))
    (U : Set E)
    (hb : ∀ᶠ y in 𝓝 x, StackAt K i F S (m y) y (b y) ∧ ∀ u, b y u ∈ U)
    {k : ℕ} (hk : 0 < k) (hp : ∀ q u, b x (waistShift q k u) = b x u) :
    ∃ T : WaistTube K i, T.Aligned (d / 2) ∧ T.display T.marked = x ∧
      (∀ n ∈ T.window, ∀ u, T.maps n u ∈ U) ∧
      ∀ q ∈ T.slots, cuff T.pants q T.marked < d := by
  have ha := (active_read h₁ K.stable F hj _ hl).2
  have hf := (hb.self_of_nhds.1.2.2 0).2.2
  rw [hb.self_of_nhds.1.1] at hf
  obtain ⟨r, hr₀, _, hr'⟩ := mark_section K hK i hx hf hm he ha
  have ht : Tendsto r (𝓝 (m x)) (𝓝 x) := by
    simpa only [hr₀] using hr'.self_of_nhds.1.tendsto
  have hs' : ∀ᶠ y in 𝓝 x, ∀ q ∈ S, cuff D q (m y) < 1 / 2 := by
    apply eventually_all.mpr
    intro q
    by_cases hq : q ∈ S
    · exact ((hm.cuff_regular F q).continuousAt.eventually
        (gt_mem_nhds ((hs q hq).trans_le hd'))).mono fun _ hy _ => hy
    exact Eventually.of_forall fun _ h => (hq h).elim
  have hp' := stack_period_near K i hS (hb.mono fun _ hy => hy.1) hc hp
  have hshort := nearby_shorts (hr := hr) (t := t) hm D hd hd'
  have hlo := (hm.cuff_regular F j).continuousAt.eventually (gt_mem_nhds hl)
  obtain ⟨W, hW, ho, hw⟩ := _root_.mem_nhds_iff.mp
    (hr'.and (ht.eventually (hb.and (hp'.and (hs'.and (hshort.and hlo))))))
  have h₀ (n : X₁) (hn : n ∈ W) : cuff D j n < turnRadius := by
    have h := (hW hn).2.2.2.2.2
    change cuff D j (m (r n)) < turnRadius at h
    rwa [(hW hn).1.2] at h
  obtain ⟨p⟩ := marked_bump hr F (m x) W (ho.mem_nhds hw)
  let T : WaistTube K i := {
    pants := D
    frame := F
    slots := S
    nodup := hS
    period := k
    positive := hk
    marked := m x
    window := W
    isOpen := ho
    bump := p
    maps := fun n => b (r n)
    regular := fun n hn _ => hc.continuousAt.comp (f := fun a : X₁ × (A) => (r a.1, a.2))
      (((hW hn).1.1.comp continuousAt_fst).prodMk_nhds continuousAt_snd)
    periodic := fun n hn => (hW hn).2.2.1
    active := fun n hn u => (active_read h₁ K.stable F hj _
      ((waistStack_cuff hr F S u n j).trans_lt (h₀ n hn))).2
    reads := by
      intro n hn u
      have h := ((hW hn).2.1.1.2.2 u)
      rw [(hW hn).1.2] at h
      exact h }
  refine ⟨T, ⟨j, hj', hj, ?_, ?_⟩, ?_, fun n hn => (hW hn).2.1.2, hs⟩
  · intro n hn
    have h := h₀ _ (T.window_at n hn)
    change cuff D j (slice hr F S (m x) n) < turnRadius at h
    rwa [slice, waistStack_cuff] at h
  · intro n hn w h
    have hw' := hW (T.window_at n hn)
    have h' := hw'.2.2.2.1
    have h'' := hw'.2.2.2.2.1
    rw [hw'.1.2] at h' h''
    exact hL w (h'' w (slice_shorts hr F S (m x) n ((half_lt_self hd).le.trans hd') h' w h))
  change b (r (slice hr F S (m x) (m x))) (motion hr F S (m x) (m x)) = x
  rw [slice_fixed, hr₀, show motion hr F S (m x) (m x) = 0 by funext q; simp [motion]]
  exact hb.self_of_nhds.1.1

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
