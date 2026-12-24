import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackActual
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnsAll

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

theorem stack_normal_patch (hK : ActualReflection h₁ K.J) (l : N) (x₀ : E)
    (hx₀ : x₀ ∈ (Y₀).chart (J l)) (hz : (sectionAt hr t).coord (J l) x₀ = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 x₀, x ∈ interior hr (J l) →
      c₁ x ∈ ((H₀).piece l).support → ∀ m : E → X₁, Represented m x →
      (∀ᶠ y in 𝓝 x, K.projection (J l) y = π₁ (m y)) →
      ∀ (D : ReferencePants (R₁) (P₁) g) (F : ClassicalFNCoordinates D 0)
        (j : I₁), BasedWaist D j 0 t.succ → cuff D j (m x) < turnRadius →
      ∀ (S : List I₁), S.Nodup → j ∉ S → (∀ q ∈ S, cuff D q (m x) < δ) →
      ContDiffAt ℝ 1 (coords F ∘ m) x → ∀ Ω₀ : Alt d₀ 2,
      (∀ v w, Ω₀ ![v, w] = cuffPairing F m x v w) → liouville Ω₀ ≠ 0 →
      ∃ C V' : E → ℝ, ContDiffAt ℝ 1 C x ∧ ContDiffAt ℝ 1 V' x ∧ V' x ∈ Icc (0 : ℝ) 1 ∧
      (∀ q ∈ S, ∀ τ, StackSpeed (hr := hr) (D := D) m x Ω₀ q τ →
        liftedAngle hr t (J l) C x ![τ] = 0 ∧ fderiv ℝ V' x τ = 0) ∧
      ∀ τ, StackSpeed (hr := hr) (D := D) m x Ω₀ j τ →
        liftedAngle hr t (J l) C x ![τ] = 1 ∧ fderiv ℝ V' x τ = 0 := by
  obtain ⟨p, _, hp⟩ := K.centered_patch_nodes hK (J l) x₀ hx₀ hz K.turns_all
  have hd : p.domain ∈ 𝓝 x₀ := by
    filter_upwards [hp] with y hy
    apply p.covered
    exact (subset_tsupport p.weight (show p.weight y ≠ 0 by rw [hy]; exact one_ne_zero))
  obtain ⟨δ, hδ, hδ'⟩ := actual_stack K hK (J l) x₀ hx₀ hz _ hd
  obtain ⟨ε, hε, hε'⟩ := stack_normal K hK
  refine ⟨min δ ε, lt_min hδ hε, ?_⟩
  filter_upwards [hδ'] with x h hx hx' m hm he D F j hj hl S hS hj' hs hc Ω₀ hΩ hn
  obtain ⟨b, hb, hb', k, hk, hk'⟩ := h hx m hm he D F S hS
    (fun q hq => (hs q hq).trans_le (min_le_left _ _))
  have hP : ∀ᶠ y in 𝓝 x, ∀ u, K.PhaseAt (J l) p.outer p.weight p.orbit p.shift p.unit (b y u) :=
    hb'.mono fun _ hy u => p.phase _ (hy.2 u) (hy.1.2.2 u).1
  apply hε' l D F j hj S hS hj' m x hx' hl
    (fun q hq => (hs q hq).trans_le (min_le_right _ _)) hc Ω₀ hΩ hn b
    (hb'.mono fun _ hy => hy.1) k hk (fun j _ => hk' j) _ _ _ _ _ hP
  · filter_upwards [represented_near (hr := hr) hm, eventually_eventually_nhds.mpr hb', hP]
      with y hy hy' hy''
    exact stack_plot_read K (J l) hy hb (hy'.mono fun _ hv => hv.1)
      (fun u => (hy'' u).2.2.2.2.1)
  · exact stack_plot_read K (J l) hm hb (hb'.mono fun _ hy => hy.1)
      (fun u => (p.regular _ (hb'.self_of_nhds.1.2.2 u).1).2)
  exact fun u => p.bounds _

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
