import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackPrimary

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

def StackSpeed {D : ReferencePants (R₁) (P₁) g} (m : E → X₁) (x : E)
    (Ω₀ : Alt d₀ 2) (j : I₁) (τ : E) : Prop :=
  ∀ v, Ω₀ ![τ, v] = -(cuff D j (m x) * fderiv ℝ (cuff D j ∘ m) x v)

set_option maxHeartbeats 1000000 in
-- Simultaneous evaluation of the angle and weights uses the common chart and torus lift.
theorem stack_normal (hK : ActualReflection h₁ K.J) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (l : N) (D : ReferencePants (R₁) (P₁) g)
      (F : ClassicalFNCoordinates D 0) (j : I₁), BasedWaist D j 0 t.succ →
      ∀ (S : List I₁), S.Nodup → j ∉ S → ∀ (m : E → X₁) (x : E),
      c₁ x ∈ ((H₀).piece l).support → cuff D j (m x) < turnRadius →
      (∀ q ∈ S, cuff D q (m x) < δ) → ContDiffAt ℝ 1 (coords F ∘ m) x →
      ∀ (Ω₀ : Alt d₀ 2), (∀ v w, Ω₀ ![v, w] = cuffPairing F m x v w) → liouville Ω₀ ≠ 0 →
      ∀ (b : E → (A) → E), (∀ᶠ y in 𝓝 x, StackAt K (J l) F S (m y) y (b y)) →
      ∀ (k : ℕ), 0 < k → (∀ q ∈ S, ∀ u, b x (waistShift q k u) = b x u) →
      ∀ (U : Set E) (v B : E → ℝ) (p : E → ℝ → E) (w : E → ℂ),
      (∀ᶠ y in 𝓝 x, ∀ u, K.PhaseAt (J l) U v p B w (b y u)) →
      (∀ᶠ y in 𝓝 x, ∀ u, ContDiffAt ℝ 1 (w ∘ uncurry b) (y, u)) →
      (∀ u, ContDiffAt ℝ 1 (fun z => (v (uncurry b z) : ℂ)) (x, u)) →
      (∀ u, v (b x u) ∈ Icc (0 : ℝ) 1) →
      ∃ C V' : E → ℝ, ContDiffAt ℝ 1 C x ∧ ContDiffAt ℝ 1 V' x ∧ V' x ∈ Icc (0 : ℝ) 1 ∧
      (∀ q ∈ S, ∀ τ, StackSpeed (hr := hr) (D := D) m x Ω₀ q τ →
        liftedAngle hr t (J l) C x ![τ] = 0 ∧ fderiv ℝ V' x τ = 0) ∧
      ∀ τ, StackSpeed (hr := hr) (D := D) m x Ω₀ j τ →
        liftedAngle hr t (J l) C x ![τ] = 1 ∧ fderiv ℝ V' x τ = 0 := by
  obtain ⟨δ, hδ, hd⟩ := secondStack_zero K hK
  refine ⟨δ, hδ, ?_⟩
  intro l D F j hj S hS hj' m x hx hl hs hm Ω₀ hΩ₀ hn b hb k hk hp U v B p w h hw hv hv'
  let W := fun y u => w (b y u)
  let f := fun y u => (v (b y u) : ℂ)
  obtain ⟨h₀, hc, he⟩ := hb.self_of_nhds
  have hx' : x ∈ interior hr (J l) := h₀ ▸ (he 0).1
  have h' : ∀ᶠ y in 𝓝 x, K.PhaseAt (J l) U v p B w y := by
    filter_upwards [h, hb] with y hy hy'
    exact hy'.1 ▸ hy 0
  have hB : Continuous (B ∘ b x) := continuous_iff_continuousAt.mpr fun u =>
    (h.self_of_nhds u).2.1.comp hc.continuousAt
  have hZ (i) (hi : i ∈ S) : ZeroWinding (fun r => W x (waistShift i r 0)) :=
    hd l D F j hj S hS hj' (m x) hs (b x) B w (by rwa [h₀]) hc hB
      (fun u => ⟨(he u).1, (he u).2.1, (h.self_of_nhds u).2.2.1⟩) i hi k hk (hp i hi)
  have hw' : ∀ᶠ y in 𝓝 x, ∀ u, ContDiffAt ℝ 1 (uncurry W) (y, u) ∧ W y u ≠ 0 := by
    filter_upwards [hw, h] with y hy hy' u
    refine ⟨hy u, norm_ne_zero_iff.mp ?_⟩
    change ‖w (b y u)‖ ≠ 0
    rw [(hy' u).2.2.2.2.2.1]
    exact one_ne_zero
  have hz := ((sectionAt hr t).smooth (J l)).contDiffAt
    (((Y₀).chartOpen (J l)).mem_nhds hx'.1)
  obtain ⟨C, hC, hzero, hunit⟩ := multiWaist_angle S hk (hz.of_le (by simp))
    (section_nonzero hr t _ hx'.1 hx'.2.2) (K.phase_correction _ hx' h') hw'
    ((hb.and h').mono fun y hy => by unfold W; rw [hy.1.1, hy.2.2.2.1])
    (fun i hi u => congrArg w (hp i hi u)) hZ
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hf (u) : ContDiffAt ℝ 1 (uncurry f) (x, u) := hv u
  have hd' (u) : ‖f x u - (1 / 2 : ℂ)‖ ≤ (1 / 2 : ℝ) := by
    rw [show f x u - (1 / 2 : ℂ) = ((v (b x u) - 1 / 2 : ℝ) : ℂ) by simp [f],
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    obtain ⟨h₁', h₂'⟩ := hv' u
    constructor <;> linarith
  refine ⟨C, waistWeight S k f, hC, waistWeight_regular S hk' hf,
    waistWeight_bound S hk' hf hd', ?_, ?_⟩
  · intro q hq τ hτ
    obtain ⟨c, hc₀, hc', hm'⟩ := waist_path (hr := hr) F hm Ω₀ hΩ₀ hn q hτ
    have hu := stack_shift K (J l) hS hb q hq hc₀ hc'.continuousAt hm'
    constructor
    · apply hzero q hq c τ hc₀ hc'
      filter_upwards [hu] with r hur u
      exact congrArg w (congrFun hur u)
    apply waistWeight_zero hk' hf q hq (fun u => congrArg (fun z => (v z : ℂ)) (hp q hq u))
      hc₀ hc'
    exact hu.mono fun r hr' => funext fun u =>
      congrArg (fun z => (v z : ℂ)) (congrFun hr' u)
  intro τ hτ
  obtain ⟨c, hc₀, hc', hm'⟩ := waist_path (hr := hr) F hm Ω₀ hΩ₀ hn j hτ
  have hu := stack_primary K (J l) hj hb hl h.self_of_nhds hc₀ hc'.continuousAt hm'
  refine ⟨hunit c τ hc₀ hc' (hu.mono fun _ hr' u => (hr' u).1), ?_⟩
  apply waistWeight_speed S hk' hf hc₀ hc'
  filter_upwards [hu] with r hur
  have ht : f (c r) = f x := funext fun u => congrArg Complex.ofReal (hur u).2
  rw [waistWeight, ht, waistWeight]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
