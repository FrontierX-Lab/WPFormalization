import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNMeasured

/-! Transferring the positive sign through a.e. differentiable local lifts. -/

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

variable {d : ℕ} {Q : Type} {p π : RealModel d → Q} {D : Set (RealModel d)}
local notation "E" => RealModel d

open Pieces
variable {H : Type} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d} {m : ℕ}
  {πs : Fin m → RealModel d → Q} {δ : Fin m → RealModel d → ℝ}

theorem Branch.target_ae (B : Branch D p π) {r : E → Prop}
    (h : ∀ᵐ x : E, x ∈ B.source → r (B.lift x)) :
    ∀ᵐ y : E, y ∈ B.target → r y := by
  let S := {x | x ∈ B.source ∧ ¬r (B.lift x)}
  have hS : volume S = 0 := by
    rw [ae_iff] at h
    simpa only [S, not_imp] using h
  have hm : DifferentiableOn ℝ B.lift S :=
    fun x hx => ((B.smooth x hx.1).mono (fun _ h' => h'.1)).differentiableWithinAt
  rw [ae_iff]
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hm hS)
  intro y hy
  obtain ⟨⟨x,hx,rfl⟩,hn⟩ := not_imp.mp hy
  exact ⟨x,⟨hx,hn⟩,rfl⟩

theorem Registration.nonneg [Nonempty H] {R : P.Pairs} {W : P.FiniteCover m}
    (U : Registration R W D p πs δ H) (i : Fin m) :
    ∀ᵐ y : E, πs i y ∈ p '' D → 0 ≤ weighted R W δ i y := by
  let a := Classical.choice (inferInstance : Nonempty H)
  let T := U.tiles i a
  have h (j : ℕ) : ∀ᵐ y : E, y ∈ (T.branch j).target → 0 ≤ weighted R W δ i y := by
    apply (T.branch j).target_ae
    filter_upwards [U.jacobian] with x hx
    intro h'
    have hJ := hx ((T.branch j).inside h') i a j h'
    refine mul_nonneg ((W.normalized R i).nonneg _) ?_
    apply le_of_not_gt
    intro hn
    exact zero_lt_one.not_ge (hJ.ge.trans (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) hn.le))
  filter_upwards [ae_all_iff.mpr h,T.covers] with y hy hc
  intro h'
  by_cases h₀ : weighted R W δ i y = 0
  · exact h₀.ge
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hc h' h₀)
  exact hy j hj

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
