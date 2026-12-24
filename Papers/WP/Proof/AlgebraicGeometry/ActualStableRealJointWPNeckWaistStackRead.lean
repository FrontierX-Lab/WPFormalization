import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackPlot
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackNormal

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

theorem read_real (i : J₀) (y : E) (m : X₁) :
    readsPoint K i (c₁ y) m ↔ y ∈ interior hr i ∧ K.projection i y = π₁ m := by
  constructor
  · rintro ⟨hy, hs, he⟩
    have h : y ∈ smoothOpen h₁ i := ⟨((Drop.select hr).choose i).inside hy, hs⟩
    refine ⟨⟨hy, h⟩, ?_⟩
    rw [MeasuredCut.projection, K.J.point_eq h₁ _ _ h]
    exact he
  rintro ⟨hy, he⟩
  rw [MeasuredCut.projection, K.J.point_eq h₁ _ _ hy.2] at he
  exact ⟨hy.1, hy.2.2, he⟩

theorem represented_near {x : E} {m : E → X₁} (hm : Represented m x) :
    ∀ᶠ y in 𝓝 x, Represented m y := by
  obtain ⟨u, hu, he⟩ := hm
  filter_upwards [regular_near hu, eventually_eventually_nhds.mpr he]
    with y hy ht using ⟨u, hy, ht⟩

theorem stack_plot_read (i : J₀) {D : ReferencePants (R₁) (P₁) g}
    {F : ClassicalFNCoordinates D 0} {S : List I₁}
    {m : E → X₁} {x : E} (hm : Represented m x) {b : E → (A) → E}
    (hc : Continuous (uncurry b))
    (h : ∀ᶠ y in 𝓝 x, StackAt K i F S (m y) y (b y))
    {w : E → ℂ} (hw : ∀ u, RegularRead hr (K.projection i) w (b x u)) :
    ∀ u, ContDiffAt ℝ 1 (w ∘ uncurry b) (x, u) := by
  intro u
  apply hw u (uncurry b) rfl hc.continuousAt _ (waistStack_plot F S hm u)
  filter_upwards [(continuous_fst.tendsto (x, u)).eventually h] with z hz
  exact (hz.2.2 z.2).2.1.symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
