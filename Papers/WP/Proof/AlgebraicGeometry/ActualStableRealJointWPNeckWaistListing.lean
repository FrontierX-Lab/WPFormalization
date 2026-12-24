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

theorem nearby_shorts {m : E → X₁} {x : E} (hm : Represented m x)
    (D : ReferencePants (R₁) (P₁) g) {δ : ℝ} (hδ : 0 < δ) (h₀ : δ ≤ 1 / 2) :
    ∀ᶠ y in 𝓝 x, ∀ w : Outside.curves (P₁) 0 t.succ,
      Outside.distance (m y) w.val < δ / 2 → Outside.distance (m x) w.val < δ := by
  obtain ⟨T, hT⟩ := Outside.nearby D 0 t.succ (m x)
  have h : ∀ᶠ y in 𝓝 x, ∀ w ∈ T, Outside.distance (m y) w.val < δ / 2 →
      Outside.distance (m x) w.val < δ := by
    apply (eventually_all_finset T).mpr
    intro w _
    by_cases hw : Outside.distance (m x) w.val < δ
    · exact Eventually.of_forall fun _ _ => hw
    have hl := (half_lt_self hδ).trans_le (le_of_not_gt hw)
    have hc := (Outside.distance_continuous w).continuousAt.comp hm.continuous
    exact (hc.eventually (lt_mem_nhds hl)).mono fun _ hy ht => (hy.not_gt ht).elim
  filter_upwards [h, hm.continuous.eventually hT] with y hy hy' w hw
  exact hy w (hy' w (hw.trans_le ((half_lt_self hδ).le.trans h₀))) hw

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
