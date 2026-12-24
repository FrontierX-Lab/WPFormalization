import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistAngleOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackOpen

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

def AngularAt (i : J₀) (S : List I₁) {D : ReferencePants (R₁) (P₁) g}
    (m : E → X₁) (C : E → ℝ) (y : E) : Prop :=
  ContDiffAt ℝ 1 C y ∧
    (liouville (K.N.metrics.curvature 0 i y) ≠ 0 →
    (∀ q ∈ S, ∀ τ, StackSpeed (hr := hr) (D := D) m y (K.N.metrics.curvature 0 i y) q τ →
      liftedAngle hr t i C y ![τ] = 0) ∧
    ∀ τ, (∀ v, K.N.metrics.curvature 0 i y ![τ, v] = -fderiv ℝ (K.moment i) y v) →
      liftedAngle hr t i C y ![τ] = 1)

set_option maxHeartbeats 1300000 in
-- A single phase must work on one neighborhood for every nondegenerate tangent test.
theorem angle_open (hK : ActualReflection h₁ K.J) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (l : N) (D : ReferencePants (R₁) (P₁) g)
      (F : ClassicalFNCoordinates D 0) (j : I₁), BasedWaist D j 0 t.succ →
      ∀ (S : List I₁), S.Nodup → j ∉ S → ∀ (m : E → X₁) (x : E),
      c₁ x ∈ ((H₀).piece l).support → cuff D j (m x) < turnRadius →
      (∀ q ∈ S, cuff D q (m x) < δ) → Represented m x →
      (∀ᶠ y in 𝓝 x, K.projection (J l) y = π₁ (m y)) →
      ∀ (b : E → (A) → E), Continuous (uncurry b) →
        (∀ᶠ y in 𝓝 x, StackAt K (J l) F S (m y) y (b y)) →
      ∀ (k : ℕ), 0 < k → (∀ q v, b x (waistShift q k v) = b x v) →
      ∀ p : K.PhasePatch (J l), (∀ᶠ y in 𝓝 x, ∀ u, b y u ∈ p.domain) →
      ∃ C : E → ℝ, ∀ᶠ y in 𝓝 x, AngularAt K (J l) S (D := D) m C y := by
  obtain ⟨δ, hδ, hd⟩ := secondStack_zero K hK
  refine ⟨δ, hδ, ?_⟩
  intro l D F j hj S hS hj' m x hx hl hs hm hm' b hcb hb k hk hp p hdom
  let W := fun y u => p.unit (b y u)
  have h := (hb.and hdom).mono fun y hy u => p.phase _ (hy.2 u) (hy.1.2.2 u).1
  have hper := stack_period_near K (J l) hS hb hcb hp
  obtain ⟨h₀, hc, he⟩ := hb.self_of_nhds
  have hx' : x ∈ interior hr (J l) := h₀ ▸ (he 0).1
  have h' := (h.and hb).mono fun y hy => hy.2.1 ▸ hy.1 0
  have hB : Continuous (p.shift ∘ b x) := continuous_iff_continuousAt.mpr fun u =>
    (h.self_of_nhds u).2.1.comp hc.continuousAt
  have hZ (i) (hi : i ∈ S) : ZeroWinding (fun r => W x (waistShift i r 0)) :=
    hd l D F j hj S hS hj' (m x) hs (b x) _ _ (by rwa [h₀]) hc hB
      (fun u => ⟨(he u).1, (he u).2.1, (h.self_of_nhds u).2.2.1⟩) i hi k hk (hp i)
  have hw' : ∀ᶠ y in 𝓝 x, ∀ u, ContDiffAt ℝ 1 (uncurry W) (y, u) ∧ W y u ≠ 0 := by
    filter_upwards [represented_near (hr := hr) hm, eventually_eventually_nhds.mpr hb, h]
      with y hy hy' hy'' u
    refine ⟨stack_plot_read K (J l) hy hcb hy' (w := p.unit)
      (fun v => (hy'' v).2.2.2.2.1) u, norm_ne_zero_iff.mp ?_⟩
    change ‖p.unit (b y u)‖ ≠ 0
    rw [(hy'' u).2.2.2.2.2.1]
    exact one_ne_zero
  have hz := ((sectionAt hr t).smooth (J l)).contDiffAt
    (((Y₀).chartOpen (J l)).mem_nhds hx'.1)
  obtain ⟨C, hC⟩ := multiWaist_open S hk (hz.of_le (by simp))
    (section_nonzero hr t _ hx'.1 hx'.2.2) (K.phase_correction _ hx' h') hw'
    ((hb.and h').mono fun y hy => by unfold W; rw [hy.1.1, hy.2.2.2.1])
    (hper.mono fun _ hv i _ u => congrArg p.unit (hv i u)) hZ
  refine ⟨C, ?_⟩
  filter_upwards [hC, (interior_open hr (J l)).eventually_mem hx', represented_near (hr := hr) hm,
    eventually_eventually_nhds.mpr hm', eventually_eventually_nhds.mpr hb, h,
    (hm.cuff_regular F j).continuousAt.eventually (gt_mem_nhds hl)]
    with y ⟨hy, hzero, hunit⟩ hi hmy hmy' hby hpy hly
  refine ⟨hy, ?_⟩
  intro hn
  obtain ⟨G, hg, hg'⟩ := K.marked_plots (J l) hi.2 hmy hmy' 1 D F
  let M := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  have hv : (BorderedWP.move (P₁) 0 M 1) ∘ m = m := funext fun _ => M.action.one_smul _
  rw [hv] at hg hg'
  constructor
  · intro q hq τ hτ
    obtain ⟨c, hc₀, hc', hmc⟩ := waist_path (hr := hr) G hg _ hg' hn q hτ
    have hu := stack_shift K (J l) hS hby q hq hc₀ hc'.continuousAt
      (hmc.mono fun r hr' => hr'.trans (waistTurn_change G F q r _))
    apply hzero q hq c τ hc₀ hc'
    exact hu.mono fun r hur u => congrArg p.unit (congrFun hur u)
  intro τ hτ
  obtain ⟨c, hc₀, hc', hmc⟩ := waist_path (hr := hr) G hg _ hg' hn j
    (primary_speed K (J l) hmy hmy' G hj hly hτ)
  have hu := stack_primary K (J l) hj hby hly hpy hc₀ hc'.continuousAt
    (hmc.mono fun r hr' => hr'.trans (waistTurn_change G F j r _))
  exact hunit c τ hc₀ hc' (hu.mono fun _ hr' u => (hr' u).1)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
