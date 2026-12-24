import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistMarkedBump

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

def deckReduce (k r : ℝ) := r - k * (⌊r / k⌋ : ℝ)

theorem deckReduce_zero (k : ℝ) : deckReduce k 0 = 0 := by simp [deckReduce]

theorem deckReduce_bounds {k : ℝ} (hk : 0 < k) (r : ℝ) :
    deckReduce k r ∈ Ico (0 : ℝ) k := by
  have h := (le_div_iff₀ hk).mp (Int.floor_le (r / k))
  have h' := (div_lt_iff₀ hk).mp (Int.lt_floor_add_one (r / k))
  unfold deckReduce
  constructor <;> linarith

theorem deckReduce_period {k : ℝ} (hk : 0 < k) (r : ℝ) (n : ℤ) :
    deckReduce k (r + k * n) = deckReduce k r := by
  unfold deckReduce
  rw [add_div, mul_div_cancel_left₀ _ hk.ne', Int.floor_add_intCast, Int.cast_add]
  ring

def tubePoint (S : List I₁) (m₀ : X₁) (k : ℝ) (m : X₁) :=
  waistStack hr F S (fun i => deckReduce k (motion hr F S m₀ m i)) (slice hr F S m₀ m)

def tube (S : List I₁) (k : ℝ) (L : Set X₁) : Set X₁ :=
  (fun p : X₁ × (A) => waistStack hr F S p.2 p.1) ''
    (L ×ˢ Icc (0 : A) (fun _ => k))

theorem tube_compact (S : List I₁) (k : ℝ) {L : Set X₁} (hL : IsCompact L) :
    IsCompact (tube hr F S k L) :=
  (hL.prod isCompact_Icc).image (waistStack_cont hr F S)

theorem tube_mem (S : List I₁) (m₀ : X₁) {k : ℝ} (hk : 0 < k) {L : Set X₁} (m : X₁)
    (h : slice hr F S m₀ m ∈ L) : tubePoint hr F S m₀ k m ∈ tube hr F S k L := by
  let v := fun i => deckReduce k (motion hr F S m₀ m i)
  exact ⟨(slice hr F S m₀ m, v),
    ⟨h, fun i => (deckReduce_bounds hk _).1, fun i => (deckReduce_bounds hk _).2.le⟩, rfl⟩

theorem slice_zero (S : List I₁) (hS : S.Nodup) (m₀ m : X₁) :
    motion hr F S m₀ (slice hr F S m₀ m) = 0 ∧
    slice hr F S m₀ (slice hr F S m₀ m) = slice hr F S m₀ m := by
  obtain ⟨h, h'⟩ := slice_stack hr F S hS m₀ m (-motion hr F S m₀ m)
    (by intro j hj; simp [motion, hj])
  exact ⟨h.trans (add_neg_cancel _), h'⟩

theorem tubePoint_read (S : List I₁) (hS : S.Nodup) (m₀ : X₁) (k : ℝ) (m : X₁) :
    motion hr F S m₀ (tubePoint hr F S m₀ k m) =
      (fun i => deckReduce k (motion hr F S m₀ m i)) ∧
    slice hr F S m₀ (tubePoint hr F S m₀ k m) = slice hr F S m₀ m := by
  obtain ⟨h, h'⟩ := slice_stack hr F S hS m₀ (slice hr F S m₀ m)
    (fun i => deckReduce k (motion hr F S m₀ m i)) (by
      intro i hi
      simp [motion, hi, deckReduce_zero])
  rw [(slice_zero hr F S hS m₀ m).1, zero_add] at h
  exact ⟨h, h'.trans (slice_zero hr F S hS m₀ m).2⟩

theorem tubePoint_stack (S : List I₁) (hS : S.Nodup) (m₀ : X₁) {k : ℝ}
    (hk : 0 < k) (m : X₁) (z : I₁ → ℤ) (hz : ∀ j ∉ S, z j = 0) :
    tubePoint hr F S m₀ k (waistStack hr F S (fun j => k * z j) m) =
      tubePoint hr F S m₀ k m := by
  obtain ⟨h, h'⟩ := slice_stack hr F S hS m₀ m (fun j => k * z j)
    (by intro i hi; simp [hz i hi])
  unfold tubePoint
  simp only [h, h', Pi.add_apply, deckReduce_period hk]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
