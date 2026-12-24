import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistHorizontalPatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeMeanSpeed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeCutoff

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
def WaistTube.PhaseData.patch {K : MeasuredCut hr t a} {i : J₀} {δ : ℝ}
    {p : K.PhasePatch i} {T : WaistTube K i}
    (P : T.PhaseData p δ) (hp : p.CenteredPatch) : HorizontalPatch K i (min δ (1 / 2)) where
  base := p
  centered := hp
  shift := P.mean
  weight := T.cutoff
  domain := {x | T.mass x ≠ 0}
  isOpen := isOpen_ne_fun T.mass_regular.continuous continuous_const
  inside := fun _ hx => T.mass_interior hx
  withinBase := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := T.mass_covered (subset_tsupport T.mass hx)
    exact P.inside _ (T.window_at n hn) _
  bounds := fun _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  smooth := T.cutoff_regular
  compact := T.cutoff_compact
  covered := T.cutoff_covered
  regular := fun _ hx => P.mean_regular hx
  primary := fun _ hx hn _ ht => ⟨P.mean_primary (T.mass_interior hx) hx hn ht,
    T.cutoff_speed (T.mass_primary P.aligned (T.mass_interior hx).2 hn ht)⟩
  secondary := fun _ hx hn _ hm he w hw _ ht =>
    ⟨P.mean_secondary (T.mass_interior hx) hx hn hm he w hw ht,
      T.cutoff_speed (T.mass_secondary P.aligned (T.mass_interior hx).2 hn hm he w hw ht)⟩

def HorizontalPatch.restrict {K : MeasuredCut hr t a} {i : J₀} {δ ε : ℝ}
    (p : HorizontalPatch K i δ) (h : ε ≤ δ) : HorizontalPatch K i ε :=
  { p with
    secondary := fun x hx hn m hm he w hw => p.secondary x hx hn m hm he w (hw.trans_le h) }

theorem horizontal_patch (hK : ActualReflection h₁ K.J) (l : N) (x₀ : E)
    (hx₀ : x₀ ∈ (Y₀).chart (J l)) (hz : (sectionAt hr t).coord (J l) x₀ = 0) :
    ∃ d : ℝ, 0 < d ∧
      ∀ᶠ x in 𝓝 x₀, x ∈ interior hr (J l) → c₁ x ∈ ((H₀).piece l).support →
      K.moment (J l) x < d →
      ∃ q : HorizontalPatch K (J l) d, ∀ᶠ y in 𝓝 x, q.weight y = 1 := by
  obtain ⟨p, d, hp, hd, _, h⟩ := prepared_tube K hK l x₀ hx₀ hz
  let r := min (d ^ 2 / 2) (min (d / 2) (1 / 2))
  have hr' : 0 < r := by unfold r; positivity
  refine ⟨r, hr', ?_⟩
  filter_upwards [h] with x hx hi hs ha
  obtain ⟨T, he, ⟨P⟩⟩ := hx hi hs (ha.trans_le (min_le_left _ _))
  refine ⟨(P.patch hp).restrict (min_le_right _ _), ?_⟩
  rw [← he]
  exact T.cutoff_center

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
