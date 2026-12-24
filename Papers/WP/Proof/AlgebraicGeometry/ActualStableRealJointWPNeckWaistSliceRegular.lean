import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistSlice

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
variable (hr)
variable {D : ReferencePants (actualWPReference g (n + 1) (stable_succ hr))
    (actualWPPeripheral g (n + 1) (stable_succ hr)) g} (F : ClassicalFNCoordinates D 0)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {z : Z} {m : Z → BorderedWP.MarkedClass (actualWPPeripheral g (n + 1) (stable_succ hr)) 0}

def waistFrame (x : X₁) := ((intrinsicFN F).chart x).val

theorem waistFrame_regular (hm : Represented m z) :
    ContDiffAt ℝ 1 (waistFrame hr F ∘ m) z := by
  have hp := waist_plot (hr := hr) hm
  have h := hp.2 F 1
  let M := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  have hv : BorderedWP.move (P₁) 0 M 1 ∘ m = m := funext fun _ => M.action.one_smul _
  change ContDiffAt ℝ 1 (waistFrame hr F ∘ (BorderedWP.move (P₁) 0 M 1 ∘ m)) z at h
  rw [hv] at h
  exact h

theorem turnCoordinate_regular (hm : Represented m z) :
    ContDiffAt ℝ 1 (turnCoordinate hr F ∘ m) z := by
  have h := waistFrame_regular hr F hm
  apply contDiffAt_pi.mpr
  intro j
  exact ((contDiffAt_pi.mp h.snd j).div (hm.cuff_regular F j) (turnCoordinate_pos hr F _ _).ne')

theorem motion_regular (S : List I₁) (m₀ : X₁) (hm : Represented m z) :
    ContDiffAt ℝ 1 (motion hr F S m₀ ∘ m) z := by
  apply contDiffAt_pi.mpr
  intro j
  by_cases hj : j ∈ S
  · simp only [motion, Function.comp_apply, ite_eq_left hj]
    exact (contDiffAt_pi.mp (turnCoordinate_regular hr F hm) j).sub contDiffAt_const
  simp only [motion, Function.comp_apply, ite_eq_right hj]
  exact contDiffAt_const

theorem stack_represented (S : List I₁) (hm : Represented m z) {u : Z → A}
    (hu : ContDiffAt ℝ 1 u z) :
    Represented (fun y => waistStack hr F S (u y) (m y)) z := by
  induction S with
  | nil => exact hm
  | cons j S ih =>
    let f := fun y => waistStack hr F S (u y) (m y)
    have hc : ContDiffAt ℝ 1 (fun y => u y j * cuff D j (f y)) z :=
      (contDiffAt_pi.mp hu j).mul (ih.cuff_regular F j)
    obtain ⟨r, hr', he⟩ := ih
    refine ⟨_, hr'.turns F j hc, ?_⟩
    filter_upwards [he] with y hy
    apply (coords_measurable F).injective
    change toMarkedClass (r y) = f y at hy
    change coords F (toMarkedClass (turn F (r y) j (u y j * cuff D j (f y)))) =
      coords F (waistTurn F j (u y j) (f y))
    rw [twist_affine F _ _ _ _ (turn_eq F (r y) j _), hy, waistTurn_coords]

theorem slice_represented (S : List I₁) (m₀ : X₁) (hm : Represented m z) :
    Represented (slice hr F S m₀ ∘ m) z :=
  stack_represented hr F S hm (u := fun y => -motion hr F S m₀ (m y))
    (motion_regular hr F S m₀ hm).neg

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
