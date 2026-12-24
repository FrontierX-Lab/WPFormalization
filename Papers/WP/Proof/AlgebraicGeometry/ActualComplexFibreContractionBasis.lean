import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreContractionWedge

/-! Vertical contraction is determined by the matrix of horizontal coefficients.
The two missing basis rows and columns vanish by alternation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MeasureTheory Filter WP.Geometry.Cohomology
open scoped ENNReal NNReal Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
open WP.External.TopPairing Pieces

namespace FibrePatch

open scoped TensorProduct
open Equiv

variable {d e : ℕ} (h : e = d + 1)

def horizontal (i : Fin (2 * d)) : RealModel e :=
  adaptedBasis h (finSumFinEquiv (.inl i))

private theorem slot_ext {E I : Type} [AddCommGroup E] [Module ℝ E]
    (b : Module.Basis I ℝ E) (a : E [⋀^Fin 4]→ₗ[ℝ] ℝ) (x y : E)
    (ha : ∀ i j, a ![b i, b j, x, y] = 0) (u v : E) : a ![u, v, x, y] = 0 := by
  let ev (n : ℕ) (t : Fin n → E) : (E [⋀^Fin n]→ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun l => l t
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let first := (ev 3 ![v, x, y]).comp a.curryLeft
  have he : first = 0 := by
    apply b.ext
    intro i
    let second := (ev 2 ![x, y]).comp (a.curryLeft (b i)).curryLeft
    have hs : second = 0 := b.ext (fun j => ha i j)
    exact DFunLike.congr_fun hs v
  exact DFunLike.congr_fun he u

theorem vertical_ext (β : OpenSmoothChartArrows.ModelForm (RealModel e) 4)
    (γ : OpenSmoothChartArrows.ModelForm (RealModel d) 2)
    (he : ∀ i j, β ![horizontal h i, horizontal h j, vertical h 0, vertical h 1] =
      γ ![Pi.basisFun ℝ (Fin (2 * d)) i, Pi.basisFun ℝ (Fin (2 * d)) j])
    (u v : RealModel e) :
    β ![u, v, vertical h 0, vertical h 1] = γ ![projection h u, projection h v] := by
  let b := Pi.basisFun ℝ (Fin (2 * e))
  let δ := actualRealContinuousWedge 2 2 (area h) (γ.compContinuousLinearMap (projection h))
  let a := (β - δ).toAlternatingMap
  have zeroR (w : RealModel e) (k : Fin 2) :
      a ![w, vertical h k, vertical h 0, vertical h 1] = 0 := by
    fin_cases k
    · exact a.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
    · exact a.map_eq_zero_of_eq _ (i := 1) (j := 3) rfl (by decide)
  have zeroL (w : RealModel e) (k : Fin 2) :
      a ![vertical h k, w, vertical h 0, vertical h 1] = 0 := by
    fin_cases k
    · exact a.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
    · exact a.map_eq_zero_of_eq _ (i := 0) (j := 3) rfl (by decide)
  have hm (i j : Fin (2 * e)) :
      a ![b i, b j, vertical h 0, vertical h 1] = 0 := by
    obtain ⟨i, rfl⟩ := (location h).surjective i
    obtain ⟨j, rfl⟩ := (location h).surjective j
    cases i with
    | inr i => exact zeroL (b (location h j)) i
    | inl i =>
      cases j with
      | inr j => exact zeroR (b (location h (.inl i))) j
      | inl j =>
        apply sub_eq_zero.mpr
        refine (he i j).trans ?_
        have hr := area_contraction h γ (horizontal h i) (horizontal h j)
        unfold horizontal at hr
        rw [proj_first, proj_first] at hr
        exact hr.symm
  exact (sub_eq_zero.mp (slot_ext b a _ _ hm u v)).trans (area_contraction h γ u v)

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
