import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyTurning

/-! Joint regularity of arbitrary finite words in physical twist operators. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

open Origin.Observation

theorem turn_step {a : Raw} {b : X₀} {t : L₀} (i : Fin d₀) (s : ℝ)
    (ha : BorderedWP.toMarkedClass a = shift F b t) :
    BorderedWP.toMarkedClass (turn F a i s) = shift F b (Function.update t i (t i + s)) := by
  apply (coords_measurable F).injective
  rw [twist_affine F _ _ _ _ (turn_eq F a i s),ha,(move_step F b t i s).affine F]

theorem Regular.shift_partial {u : E → Raw} {x : E} (hu : Regular u x)
    {t : E → L₀} (ht : ContDiffAt ℝ 1 t x) (s : Finset (Fin d₀)) :
    ∃ w : E → Raw, Regular w x ∧ ∀ z, BorderedWP.toMarkedClass (w z) =
      shift F (BorderedWP.toMarkedClass (u z)) (fun i => if i ∈ s then t z i else 0) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨u,hu,fun z => ?_⟩
    simp only [Finset.notMem_empty,ite_false]
    exact (shift_zero F _).symm
  | @insert i s hi ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨_,hw.turns F i (contDiffAt_pi.mp ht i),fun z => ?_⟩
    rw [turn_step F i _ (he z)]
    congr 1
    funext j
    by_cases h : j = i
    · simp [h,hi]
    simp [h]

theorem Regular.shift_all {u : E → Raw} {x : E} (hu : Regular u x)
    {t : E → L₀} (ht : ContDiffAt ℝ 1 t x) :
    ∃ w : E → Raw, Regular w x ∧ ∀ z, BorderedWP.toMarkedClass (w z) =
      shift F (BorderedWP.toMarkedClass (u z)) (t z) := by
  simpa only [Finset.mem_univ,ite_true] using hu.shift_partial F ht Finset.univ

def Represented (u : E → X₀) (x : E) : Prop :=
  ∃ a : E → Raw, Regular a x ∧ ∀ᶠ z in 𝓝 x, BorderedWP.toMarkedClass (a z) = u z

theorem Represented.shifted {u : E → X₀} {x : E} (hu : Represented u x) (t : L₀) :
    Represented (fun p : E × L₀ => shift F (u p.1) p.2) (x,t) := by
  obtain ⟨a,ha,he⟩ := hu
  have hh : Regular (fun p : E × L₀ => a p.1) (x,t) :=
    ha.comp (a := Prod.fst) contDiffAt_fst rfl
  obtain ⟨w,hw,hf⟩ := hh.shift_all F (t := Prod.snd) contDiffAt_snd
  refine ⟨w,hw,?_⟩
  filter_upwards [continuousAt_fst.eventually he] with z hz
  rw [hf,hz]

include F in
theorem Represented.cuff_regular {u : E → X₀} {x : E} (hu : Represented u x) (i : Fin d₀) :
    ContDiffAt ℝ 1 (cuff D i ∘ u) x := by
  obtain ⟨a,ha,he⟩ := hu
  apply ((ha _).length (axial F (a x) i)).congr_of_eventuallyEq
  filter_upwards [he] with z hz
  rw [Function.comp_apply,← hz,← Origin.chart_length F,F.actualLength]

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
