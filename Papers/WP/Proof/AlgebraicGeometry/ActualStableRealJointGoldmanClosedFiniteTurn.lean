import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedRecut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFiniteTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanVariableTurn

/-! Recuts and successive finite twists on a closed reference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

open Observation
local notation "Λ" => (Fin (WP.dimension g n) → ℝ)
local notation "Ix" => Fin (WP.dimension g n)

theorem closed_recut_turn (hn : n = 0)
    (R : ∀ i, Cut D i) (hp : ∀ i, ∀ b ∈ ends (R i), ForwardEnd P b)
    (he : ∀ i, (ends (R i)).length = n)
    (hu : Regular u x) {t : V → Λ} (ht : ContDiffAt ℝ 1 t x) (i : Ix) (v w : V) :
    surfaceFunctional (hu.turns F i (contDiffAt_pi.mp ht i))
        (R j) (fun b hb => (hp j b hb).peripheral) w v =
      surfaceFunctional hu (R j) (fun b hb => (hp j b hb).peripheral) w v +
        shear D u x t v w i := by
  rw [closed_recut hn _ (R j) (hp j) (he j) (R i) (hp i) (he i) v w,
    variable_turn F hu (contDiffAt_pi.mp ht i) (R i), constant_turn F hu,
    closed_recut hn hu (R i) (hp i) (he i) (R j) (hp j) (he j) v w]
  rfl

theorem closed_finite_turn (hn : n = 0)
    (R : ∀ i, Cut D i) (hp : ∀ i, ∀ b ∈ ends (R i), ForwardEnd P b)
    (he : ∀ i, (ends (R i)).length = n)
    (hu : Regular u x) {t : V → Λ} (ht : ContDiffAt ℝ 1 t x) (s : Finset Ix) :
    ∃ (y : V → Raw) (hy : Regular y x), (∀ z, toMarkedClass (y z) =
      shift F (toMarkedClass (u z)) (fun i => if i ∈ s then t z i else 0)) ∧
      ∀ (v w : V), surfaceFunctional hy (R j) (fun b hb => (hp j b hb).peripheral) w v =
        surfaceFunctional hu (R j) (fun b hb => (hp j b hb).peripheral) w v +
          ∑ i ∈ s, shear D u x t v w i := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨u,hu,fun z => ?_,fun v w => ?_⟩
    · simp only [Finset.notMem_empty, ite_false]
      exact (shift_zero F _).symm
    rw [Finset.sum_empty,add_zero]
  | @insert i s hi ih =>
    obtain ⟨y,hy,ha,hb⟩ := ih
    refine ⟨_,hy.turns F i (contDiffAt_pi.mp ht i),fun z => ?_,fun v w => ?_⟩
    · rw [turn_step F i _ (ha z)]
      congr 1
      funext k
      by_cases h : k = i
      · simp [h,hi]
      simp [h]
    rw [closed_recut_turn F hn R hp he hy ht i, hb, shear_shift F ha t, Finset.sum_insert hi]
    ring

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
