import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistMarkSection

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

theorem waistStack_add (S : List I₁) (u v : A) (m : X₁) :
    waistStack hr F S (u + v) m = waistStack hr F S v (waistStack hr F S u m) := by
  induction S with
  | nil => rfl
  | cons j S ih =>
    rw [waistStack, ih, waistStack, waistStack, waistStack_comm, Pi.add_apply, waistTurn_add]

def turnCoordinate (m : X₁) (j : I₁) := raw (intrinsicFN F) m j / cuff D j m

include F in
theorem turnCoordinate_pos (m : X₁) (j : I₁) : 0 < cuff D j m :=
  ((F.chart m).property j).trans_eq (chart_length F m j)

theorem turnCoordinate_cont : Continuous (turnCoordinate hr F) := by
  apply continuous_pi
  intro j
  have hh : Continuous (cuff (L := 0) D j) := by
    rw [show cuff (L := 0) D j = fun z => (F.chart z).val.1 j from
      funext fun z => (chart_length F z j).symm]
    fun_prop
  have ht := ((intrinsicFN F).chart.continuous.subtype_val.snd)
  exact ((continuous_apply j).comp ht).div hh fun m => (turnCoordinate_pos hr F m j).ne'

theorem turnCoordinate_turn (m : X₁) (j i : I₁) (t : ℝ) :
    turnCoordinate hr F (waistTurn F j t m) i = turnCoordinate hr F m i +
      if i = j then t else 0 := by
  unfold turnCoordinate
  rw [waistTurn_cuff, waistTurn_change F (intrinsicFN F), raw, waistTurn_chart]
  by_cases h : i = j
  · subst j
    simp only [↓reduceIte, add_div, mul_div_cancel_right₀ _ (turnCoordinate_pos hr F m i).ne']
  simp only [ite_eq_right h, add_zero]

theorem turnCoordinate_stack (S : List I₁) (hS : S.Nodup) (u : A) (m : X₁) (i : I₁) :
    turnCoordinate hr F (waistStack hr F S u m) i =
      turnCoordinate hr F m i + if i ∈ S then u i else 0 := by
  induction S with
  | nil => simp [waistStack]
  | cons j S ih =>
    obtain ⟨hj, hS'⟩ := List.nodup_cons.mp hS
    rw [waistStack, turnCoordinate_turn, ih hS']
    by_cases he : i = j
    · subst j
      simp [hj]
    simp [he]

def motion (S : List I₁) (m₀ m : X₁) : A :=
  fun j => if j ∈ S then turnCoordinate hr F m j - turnCoordinate hr F m₀ j else 0

def slice (S : List I₁) (m₀ m : X₁) := waistStack hr F S (-motion hr F S m₀ m) m

theorem motion_cont (S : List I₁) (m₀ : X₁) : Continuous (motion hr F S m₀) := by
  apply continuous_pi
  intro j
  by_cases hj : j ∈ S
  · simp only [motion, ite_eq_left hj]
    exact ((continuous_apply j).comp (turnCoordinate_cont hr F)).sub continuous_const
  simp only [motion, ite_eq_right hj]
  exact continuous_const

theorem slice_cont (S : List I₁) (m₀ : X₁) : Continuous (slice hr F S m₀) :=
  (waistStack_cont hr F S).comp (f := fun m => (m, -motion hr F S m₀ m))
    (continuous_id.prodMk (motion_cont hr F S m₀).neg)

theorem slice_stack (S : List I₁) (hS : S.Nodup) (m₀ m : X₁) (u : A)
    (hu : ∀ j ∉ S, u j = 0) :
    motion hr F S m₀ (waistStack hr F S u m) = motion hr F S m₀ m + u ∧
    slice hr F S m₀ (waistStack hr F S u m) = slice hr F S m₀ m := by
  have hm : motion hr F S m₀ (waistStack hr F S u m) = motion hr F S m₀ m + u := by
    funext j
    by_cases hj : j ∈ S
    · simp only [motion, ite_eq_left hj, turnCoordinate_stack hr F S hS, Pi.add_apply]
      ring
    simp [motion, hj, hu j hj]
  refine ⟨hm, ?_⟩
  unfold slice
  rw [hm, ← waistStack_add,
    show u + -(motion hr F S m₀ m + u) = -motion hr F S m₀ m by abel]

theorem slice_recover (S : List I₁) (m₀ m : X₁) :
    waistStack hr F S (motion hr F S m₀ m) (slice hr F S m₀ m) = m := by
  rw [slice, ← waistStack_add, neg_add_cancel, waistStack_zero]

theorem slice_fixed (S : List I₁) (m₀ : X₁) : slice hr F S m₀ m₀ = m₀ := by
  have hm : motion hr F S m₀ m₀ = 0 := by funext i; simp [motion]
  rw [slice, hm, neg_zero, waistStack_zero]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
