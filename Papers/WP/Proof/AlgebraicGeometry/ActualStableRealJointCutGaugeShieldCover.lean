import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeShieldSupport
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutPairCompact

/-! Vanishing moments on the shield accumulate only at smooth retained collision points. -/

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

theorem shield_cluster (hK : ActualReflection hr₁ K.J) {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16)
    (i : J₀) (x : V) (hx : x ∈ (Y₀).chart i)
    (hf : ∀ r : ℝ, 0 < r → ∃ᶠ y in 𝓝 x,
      y ∈ interior hr i ∧ K.shield s i y ≠ 0 ∧ K.moment i y < r) :
    (sectionAt hr t).coord i x = 0 ∧ Smooth (Y₁ i x).prestable.projection := by
  have hn : x ∉ interior hr i := by
    intro hi
    rcases K.band i hi with h|h
    · obtain ⟨y,⟨_,_,hy⟩,hy'⟩ := ((hf a K.positive).and_eventually h).exists
      exact hy.not_ge hy'
    have hp := K.moment_pos i hi
    obtain ⟨y,⟨_,_,hy⟩,hy'⟩ := ((hf _ (half_pos hp)).and_eventually
      (h.continuousAt.eventually (lt_mem_nhds (half_lt_self hp)))).exists
    exact hy.not_ge hy'.le
  exact K.shield_central hK hs hu i x hx hn
    ((hf 1 zero_lt_one).mono fun _ h => ⟨h.1,h.2.1⟩)

theorem shield_cover (hK : ActualReflection hr₁ K.J) {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16)
    (W : b₀ → Set V) (hw : ∀ b, ∀ x ∈ ((V₀).piece b).realSupport,
      (sectionAt hr t).coord (i₀ b) x = 0 → Smooth (Y₁(i₀ b)x).prestable.projection →
      W b ∈ 𝓝 x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b, ∀ y ∈ ((V₀).piece b).realSupport,
      y ∈ interior hr (i₀ b) → K.shield s (i₀ b) y ≠ 0 → K.moment (i₀ b) y < ε → y ∈ W b := by
  apply eventually_all.mpr
  intro b
  let i := ((V₀).piece b).target
  let S := {y | y ∈ interior hr i ∧ K.shield s i y ≠ 0 ∧ y ∉ W b}
  have h : ∀ x ∈ ((V₀).piece b).realSupport, ∃ r > 0, ∀ᶠ y in 𝓝[S] x, r ≤ K.moment i y := by
    intro x hx
    by_contra! hh
    have hc := K.shield_cluster hK hs hu i x (((V₀).piece b).inside hx) (by
      intro r hr'
      have hf := hh r hr'
      rw [frequently_nhdsWithin_iff] at hf
      exact hf.mono fun _ hj => ⟨hj.2.1,hj.2.2.1,hj.1⟩)
    have hf := hh 1 zero_lt_one
    rw [frequently_nhdsWithin_iff] at hf
    obtain ⟨_,⟨_,hy⟩,hy'⟩ := (hf.and_eventually (hw b x hx hc.1 hc.2)).exists
    exact hy.2.2 hy'
  have ht := compact_small (a := 0) (S := S) ((V₀).piece b).compactReal
    (K.moment i) (fun _ => 0) (fun x hx => Or.inr (h x hx))
  filter_upwards [ht] with ε he y hy hi hh hm
  by_contra hw'
  exact (lt_irrefl (0 : ℝ)) (he y hy ⟨hi,hh,hw'⟩ hm)



theorem shield_window (hK : ActualReflection hr₁ K.J) {s : ℝ} (hs : 0 < s) (hu : s ≤ 1 / 16)
    (W : J₀ → Set V) (hw : ∀ b, ∀ x ∈ ((V₀).piece b).realSupport,
      (sectionAt hr t).coord (i₀ b) x = 0 → Smooth (Y₁(i₀ b)x).prestable.projection →
      W (i₀ b) ∈ 𝓝 x) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b y, ((V₀).normalized S₀ b).realWeight y ≠ 0 →
      y ∈ interior hr (i₀ b) → K.shield s (i₀ b) y ≠ 0 → K.moment (i₀ b) y < ε →
      y ∈ W (i₀ b) := by
  filter_upwards [K.shield_cover hK hs hu (fun b => W (i₀ b)) hw] with ε he b y hy
  have hn : ((V₀).piece b).realWeight y ≠ 0 := by
    intro hz
    apply hy
    change ((V₀).piece b).realWeight y / _ = 0
    rw [hz,zero_div]
  exact he b y (((V₀).piece b).supportReal hn)

end MeasuredCut

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
