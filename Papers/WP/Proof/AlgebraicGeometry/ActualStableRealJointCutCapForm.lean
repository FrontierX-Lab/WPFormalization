import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutCapIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPointwise

/-! Global cap curvature representatives on the actual source atlas of the forgetful map. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open WP.Geometry.Cohomology
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Forget Pieces Forget.Descent WP.External.TopPairing
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)

namespace Drop

attribute [local instance] finiteType
local notation "T₀" => markedProjection hr
local notation "C₀" => sourceConnections hr
local notation "S₀" => arrows hr
local notation "E₀" => exceptionConnection (connections hr) C₀ T₀
local notation "Y₀" => realDiagram S₀
local notation "U₀" => baseCover hr
local notation "V₀" => cover hr

attribute [local instance] OpenSmoothChartArrows.evenCohomologyCommRing
  OpenSmoothChartArrows.evenCohomologyAlgebra

local notation "IC" => OpenSmoothChartArrows.integrateEven Y₀ (WP.dimension g (n + 1))
  (FiniteCover.pair S₀ V₀)

open Physical OpenSmoothChartArrows MeasureTheory WP.External

local notation "d₀" => WP.dimension g (n + 1)
local notation "W₀" => exceptionWeight U₀ V₀ T₀

section
variable {I A : Type} {d : ℕ} (C : OpenSmoothChartArrows I A (RealModel d))

def capExact (η : C.forms 1) : C.closedForms 2 :=
  ⟨C.differential 1 η, DFunLike.congr_fun (C.differential_comp_eq_zero 1) η⟩

private def classMap : C.closedForms 2 →ₗ[ℝ] C.evenCohomologyRing :=
  (DirectSum.lof ℝ ℕ C.evenClass 1).comp (C.exactForms 2).mkQ

set_option synthInstance.maxHeartbeats 160000 in
-- Use the real module on each quotient in the graded direct sum.
set_option maxHeartbeats 1500000 in
-- Resolve the cohomology ring on the actual compact presentation.
private theorem exact_zero (η : C.forms 1) : classMap C (capExact C η) = 0 := by
  have h : (C.exactForms 2).mkQ (capExact C η) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨η, rfl⟩
  rw [classMap, LinearMap.comp_apply, h, map_zero]

set_option synthInstance.maxHeartbeats 160000 in
-- Work on the same graded quotient as the curvature representatives.
set_option maxHeartbeats 1500000 in
-- The scalar actions on forms and the even quotient are both real.
private theorem read_cap (i : Fin n) (L : Fin n → ℝ) (a : ℝ)
    (w : C.closedForms 2) (p : Fin n → C.closedForms 2) (e : C.closedForms 2)
    (η : C.forms 1) :
    C.evenCohomologyClass 1
      ((2 * Real.pi ^ 2) • w + (∑ j ∈ Finset.univ.erase i, (L j ^ 2 / 2) • p j) +
        a • (-e) + capExact C η) =
      @pairAmbient n _ C.evenCohomologyCommRing C.evenCohomologyAlgebra i L
        (C.evenCohomologyClass 1 w) (fun j => C.evenCohomologyClass 1 (p j)) +
        a • (-C.evenCohomologyClass 1 e) := by
  change classMap C ((2 * Real.pi ^ 2) • w +
    (∑ j ∈ Finset.univ.erase i, (L j ^ 2 / 2) • p j) + a • (-e) + capExact C η) = _
  rw [map_add, exact_zero, add_zero, map_add, map_add, map_smul, map_sum, map_smul, map_neg]
  simp_rw [map_smul]
  rfl

end

def ambientForm (i : Fin n) (L : Fin n → ℝ) : (Y₀).closedForms 2 :=
  (2 * Real.pi ^ 2) • cotangentForm (sourceLog hr) +
    ∑ j ∈ Finset.univ.erase i, (L j ^ 2 / 2) • cotangentForm (C₀ j.succ)

def capForm (i : Fin n) (L : Fin n → ℝ) (a ε : ℝ) (η : (Y₀).forms 1) :
    (Y₀).closedForms 2 :=
  ambientForm hr i L + a • (-cotangentForm (localized hr i ε)) + capExact Y₀ η

theorem cap_form_class (i : Fin n) (L : Fin n → ℝ) (a ε : ℝ) (η : (Y₀).forms 1) :
    (Y₀).evenCohomologyClass 1 (capForm hr i L a ε η) = capClass hr i L a := by
  refine (read_cap Y₀ i L a (cotangentForm (sourceLog hr))
    (fun j => cotangentForm (C₀ j.succ)) (cotangentForm (localized hr i ε)) η).trans ?_
  have he : (Y₀).evenCohomologyClass 1 (cotangentForm (localized hr i ε)) =
      collisionClass hr i := (W₀ i).nearZero_class (sectionAt hr i) (E₀ i) ε
  rw [he]
  rfl

end Drop

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
