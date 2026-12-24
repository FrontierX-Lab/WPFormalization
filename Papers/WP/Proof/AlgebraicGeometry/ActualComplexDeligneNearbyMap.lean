import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreTestFunctions

/-! Slice a pair of inverse analytic germs on the open set preserving prescribed values. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Relative.Nearby

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F G : E × ℂ → E × ℂ) (A B : E × ℂ → Prop) (y : E)

def valid (p : E × ℂ) : Prop :=
  ∀ᶠ u in 𝓝 p, AnalyticAt ℂ F u ∧ (F u).1 = u.1 ∧ G (F u) = u ∧ A u

theorem valid.openSet : IsOpen {p | valid F G A p} :=
  isOpen_iff_mem_nhds.mpr fun _ h => eventually_eventually_nhds.mpr h

def good (z : ℂ) : Prop := valid F G A (y, z) ∧ valid G F B (F (y, z))

theorem good.openSet : IsOpen {z | good F G A B y z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  change good F G A B y z at hz
  have h : ContinuousAt (fun w : ℂ => (y,w)) z :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact inter_mem (h ((valid.openSet F G A).mem_nhds hz.1))
    ((hz.1.self_of_nhds.1.continuousAt.comp h) ((valid.openSet G F B).mem_nhds hz.2))

def slice (z : ℂ) := (F (y, z)).2

theorem to_slice {z : ℂ} (h : valid F G A (y, z)) :
    (y,slice F y z) = F (y, z) := Prod.ext h.self_of_nhds.2.1.symm rfl

theorem analytic {z : ℂ} (h : valid F G A (y, z)) : AnalyticAt ℂ (slice F y) z :=
  by
    have hj : AnalyticAt ℂ (fun w : ℂ => (y, w)) z := analyticAt_const.prod analyticAt_id
    exact ((ContinuousLinearMap.snd ℂ E ℂ).analyticAt (F (y, z))).comp_of_eq
      (h.self_of_nhds.1.comp hj) rfl

theorem good.maps {z : ℂ} (h : good F G A B y z) :
    good G F B A y (slice F y z) := by
  rw [good, to_slice F G A y h.1,h.1.self_of_nhds.2.2.1]
  exact ⟨h.2,h.1⟩

theorem inverse {z : ℂ} (h : valid F G A (y, z)) : slice G y (slice F y z) = z := by
  change (G (y, slice F y z)).2 = z
  rw [ to_slice F G A y h,h.self_of_nhds.2.2.1]

def arrow : OpenPartialHomeomorph ℂ ℂ where
  toFun := slice F y
  invFun := slice G y
  source := {z | good F G A B y z}
  target := {z | good G F B A y z}
  map_source' _ := good.maps F G A B y
  map_target' _ := good.maps G F B A y
  left_inv' _ h := inverse F G A y h.1
  right_inv' _ h := inverse G F B y h.1
  open_source := good.openSet F G A B y
  open_target := good.openSet G F B A y
  continuousOn_toFun _ h := (analytic F G A y h.1).continuousAt.continuousWithinAt
  continuousOn_invFun _ h := (analytic G F B y h.1).continuousAt.continuousWithinAt

end FibreIntegral.Relative.Nearby

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
