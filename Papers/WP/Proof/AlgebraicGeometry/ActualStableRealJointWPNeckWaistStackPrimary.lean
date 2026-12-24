import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackShift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackPhase
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhaseRegular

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

theorem stack_primary (i : J₀) {D : ReferencePants (R₁) (P₁) g}
    {F : ClassicalFNCoordinates D 0} {S : List I₁} {j : I₁} (hj : BasedWaist D j 0 t.succ)
    {m : E → X₁} {x : E} {b : E → (A) → E}
    (h : ∀ᶠ y in 𝓝 x, StackAt K i F S (m y) y (b y)) (hl : cuff D j (m x) < turnRadius)
    {U : Set E} {v B : E → ℝ} {a : E → ℝ → E} {w : E → ℂ}
    (hp : ∀ u, K.PhaseAt i U v a B w (b x u))
    {c : ℝ → E} (h₀ : c 0 = x) (hc : ContinuousAt c 0)
    (hm : ∀ᶠ r in 𝓝 (0 : ℝ), m (c r) = waistTurn F j r (m x)) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ u, w (b (c r) u) = w (b x u) * wave r ∧ v (b (c r) u) = v (b x u) := by
  obtain ⟨hb, hc', he⟩ := h.self_of_nhds
  obtain ⟨hx, _, hf⟩ := he 0
  rw [hb] at hx hf
  obtain ⟨Z, hZ, hu⟩ := stack_germ K i hx hf
  have ht : Tendsto c (𝓝 0) (𝓝 x) := h₀ ▸ hc.tendsto
  have ha (u) (r) := (hp u).2.2.2.2.2.2.2.2 r
  have ht' : Tendsto (a (b x 0)) (𝓝 0) (𝓝 x) := by
    have hq := (hp 0).2.2.2.2.2.2.2.1.tendsto 0
    rw [(hp 0).2.2.2.2.2.2.1, hb] at hq
    rwa [hb]
  filter_upwards [ht.eventually h, ht hZ, ht' hZ, hm] with r hy h₁' h₂' hm'
  let d := fun u => a (b x u) r
  have hd : Continuous d := continuous_iff_continuousAt.mpr fun u =>
    (ha u r).1.comp (f := fun v => (b x v, r)) (hc'.prodMk continuous_const).continuousAt
  have hv (u) : K.projection i (b (c r) u) = K.projection i (d u) := by
    have hl' : cuff D j (waistStack hr F S u (m x)) < turnRadius :=
      (waistStack_cuff hr F S u (m x) j).trans_lt hl
    have hq := (ha u r).2.2.2.1 _ (he u).2.1.symm
    rw [pairTurn_eq h₁ K.stable F hj _ hl'] at hq
    rw [(hy.2.2 u).2.1, hm', waistStack_comm]
    exact hq
  have heq : b (c r) = d :=
    stack_unique K i _ _ hy.2.1 hd
      (fun u => ⟨(hy.2.2 u).1, (ha u r).2.2.1, hv u, (hy.2.2 u).2.2⟩)
      (hu (hy.1.symm ▸ h₁') h₂' (hv 0))
  intro u
  rw [heq]
  exact (ha u r).2.2.2.2.2

theorem waist_path {D : ReferencePants (R₁) (P₁) g} (F : ClassicalFNCoordinates D 0)
    {m : E → X₁} {x : E} (hc : ContDiffAt ℝ 1 (coords F ∘ m) x) (Ω₀ : Alt d₀ 2)
    (he : ∀ v w, Ω₀ ![v, w] = cuffPairing F m x v w) (hn : liouville Ω₀ ≠ 0) (j : I₁)
    {τ : E} (ht : ∀ v, Ω₀ ![τ, v] = -(cuff D j (m x) * fderiv ℝ (cuff D j ∘ m) x v)) :
    ∃ c : ℝ → E, c 0 = x ∧ HasDerivAt c τ 0 ∧
      ∀ᶠ r in 𝓝 0, m (c r) = waistTurn F j r (m x) := by
  obtain ⟨u, c, _, h₀, hd, hm, _, hu⟩ := lift_waist h₁ F hc Ω₀ he hn j
  have h : τ = u := vector_unique Ω₀ hn fun v => (ht v).trans (hu v).symm
  exact ⟨c, h₀, h.symm ▸ hd, hm⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
