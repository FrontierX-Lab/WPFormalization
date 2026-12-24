import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistGerm
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeTracePair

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

structure LocalAngle (i : J₀) (δ : ℝ) where
  base : K.PhasePatch i
  centered : base.CenteredPatch
  marking : E → X₁
  shift : E → ℝ
  weight : E → ℝ
  domain : Set E
  isOpen : IsOpen domain
  inside : domain ⊆ interior hr i
  center : ∀ y ∈ domain, y ∈ base.domain ∧ base.weight y = 1
  plot : ∀ y ∈ domain, Represented marking y ∧ K.projection i y = π₁ (marking y)
  horizontal : ∀ y ∈ domain, HorizontalAt K i marking δ shift y
  bounds : ∀ y, weight y ∈ Icc (0 : ℝ) 1
  smooth : ContDiff ℝ 1 weight
  compact : HasCompactSupport weight
  covered : tsupport weight ⊆ domain

theorem local_angle (hK : ActualReflection h₁ K.J) (l : N) (x₀ : E)
    (hx₀ : x₀ ∈ (Y₀).chart (J l)) (hz : (sectionAt hr t).coord (J l) x₀ = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ x in 𝓝 x₀, x ∈ interior hr (J l) → c₁ x ∈ ((H₀).piece l).support →
      K.moment (J l) x < turnRadius ^ 2 / 2 →
      ∃ q : LocalAngle K (J l) δ, ∀ᶠ y in 𝓝 x, q.weight y = 1 := by
  obtain ⟨p, δ, hp, hd, h⟩ := horizontal_germ K hK l x₀ hx₀ hz
  refine ⟨δ, hd, ?_⟩
  filter_upwards [h] with x hs hx hs' ha
  obtain ⟨m, hm, he⟩ := chart_lift hr K.waist K.J K.O K.plots (J l) x hx.2
  obtain ⟨C, hC⟩ := hs hx hs' ha m hm he
  obtain ⟨U, hU, hopen, hu⟩ :=
    _root_.mem_nhds_iff.mp (hC.and ((represented_near (hr := hr) hm).and he))
  obtain ⟨r, hr', hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hopen.mem_nhds hu)
  let ψ : ContDiffBump x := ⟨r / 2, r, half_pos hr', half_lt_self hr'⟩
  refine ⟨⟨p, hp, m, C, ψ, U, hopen, fun y hy => (hU hy).1.1,
    fun y hy => ⟨(hU hy).1.2.1, (hU hy).1.2.2.1⟩, fun y hy => (hU hy).2,
    fun y hy => (hU hy).1.2.2.2, fun y => ⟨ψ.nonneg, ψ.le_one⟩,
    ψ.contDiff, ψ.hasCompactSupport, ?_⟩, ψ.eventuallyEq_one⟩
  rw [ψ.tsupport_eq]
  exact hrU

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
