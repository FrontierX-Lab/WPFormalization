import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutSheetContract

/-! Vanishing along one direction is preserved by the chart weight operations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}

open Holonomy

local notation "L₀" => I₀ → ℝ


namespace SheetDerivative
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x τ : E} {f u : E → ℝ}

def Vanishes (x τ : E) (f : E → ℝ) : Prop :=
  DifferentiableAt ℝ f x ∧ fderiv ℝ f x τ = 0

theorem Vanishes.mul (hf : Vanishes x τ f) (hu : Vanishes x τ u) :
    Vanishes x τ (fun y => f y * u y) := by
  refine ⟨hf.1.mul hu.1,?_⟩
  rw [fderiv_fun_mul hf.1 hu.1]
  simp [hf.2, hu.2]

theorem Vanishes.comp {F : ℝ → ℝ} (hf : Vanishes x τ f)
    (hF : DifferentiableAt ℝ F (f x)) : Vanishes x τ (F ∘ f) := by
  refine ⟨hF.comp x hf.1,?_⟩
  rw [fderiv_comp x hF hf.1, ContinuousLinearMap.comp_apply,hf.2,map_zero]

theorem Vanishes.const (c : ℝ) : Vanishes x τ (fun _ => c) :=
  ⟨differentiableAt_const _, by simp⟩

theorem Vanishes.prod {ι : Type} {s : Finset ι} {a : ι → E → ℝ}
    (h : ∀ i, Vanishes x τ (a i)) : Vanishes x τ (fun y => ∏ i ∈ s, a i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Vanishes.const (x := x) (τ := τ) 1)
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i).mul ih

theorem Vanishes.sum {ι : Type} {s : Finset ι} {a : ι → E → ℝ}
    (h : ∀ i, Vanishes x τ (a i)) : Vanishes x τ (fun y => ∑ i ∈ s, a i y) := by
  have he : HasFDerivAt (fun y => ∑ i ∈ s, a i y) (∑ i ∈ s, fderiv ℝ (a i) x) x :=
    HasFDerivAt.fun_sum fun i _ => (h i).1.hasFDerivAt
  refine ⟨he.differentiableAt,?_⟩
  rw [he.fderiv,sum_apply]
  exact Finset.sum_eq_zero fun i _ => (h i).2

theorem Vanishes.congr (hf : Vanishes x τ f) (he : u =ᶠ[𝓝 x] f) :
    Vanishes x τ u :=
  ⟨hf.1.congr_of_eventuallyEq he,by rw [he.fderiv_eq,hf.2]⟩

end SheetDerivative

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
