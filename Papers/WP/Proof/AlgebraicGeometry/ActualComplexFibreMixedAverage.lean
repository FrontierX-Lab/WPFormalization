import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMixedEntries

/-! Integrate only the coefficients that actually contribute to the projected square. -/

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

variable {g n r k d e M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family r k}
    {P : Pieces Y d} {Q : Pieces Z e} {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}

section Coefficients

variable (h : e = d + 1) (V : FiniteCover Q M) (U : FiniteCover P N)
    (D : Subdivision e M N) (β : (realDiagram S).forms 4) (γ : (realDiagram R).forms 2)


def mixedAt (j : Fin N) (x : RealModel d) : Prop :=
  ∀ i, Integrable (fun y => mixed h (weighted h V D β i j (x,y))) parameterMeasure

def mean (j : Fin N) (x : RealModel d) : Slots d :=
  ∑ i, ∫ y, mixed h (weighted h V D β i j (x,y)) ∂parameterMeasure

theorem mean_entries (j : Fin N) (x : RealModel d) (hs : mixedAt h V D β j x)
    (a b : Fin (2 * d)) : mean h V D β j x (a,b) = entries h V D β j x a b := by
  rw [mean,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => eval_integral (integrable_pi_iff.mp (hs i)) (a,b)

theorem mean_projects {q : ℕ} (hd : 2 + q = 2 * d) (he : 4 + q = 2 * e)
    (j : Fin N) (x : RealModel d) (hs : mixedAt h V D β j x)
    (w : OpenSmoothChartArrows.ModelForm (RealModel d) 2)
    (hw : ∀ a b, entries h V D β j x a b =
      w ![Pi.basisFun ℝ (Fin (2 * d)) a, Pi.basisFun ℝ (Fin (2 * d)) b])
    (A : OpenSmoothChartArrows.ModelForm (RealModel d) q) :
    (∑ i, ∫ y, localDensity h V D he β i j (x,y) A ∂parameterMeasure) =
      actualRealContinuousWedge 2 q w A
        (fun i => Pi.basisFun ℝ (Fin (2 * d)) (Fin.cast hd i)) := by
  obtain ⟨ℓ,hl⟩ := mixed_wedge h hd he A
  let z := actualRealContinuousWedge 2 2 (area h) (w.compContinuousLinearMap (projection h))
  have hm : mean h V D β j x = mixed h z := by
    funext p
    obtain ⟨a,b⟩ := p
    rw [mean_entries h V D β j x hs,hw]
    change _ = z ![horizontal h a,horizontal h b,vertical h 0,vertical h 1]
    unfold z
    rw [area_contraction]
    unfold horizontal
    rw [proj_first,proj_first]
  rw [← projected_square h hd he z w (area_contraction h w),← hl,← hm,mean,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← ℓ.integral_comp_comm (hs i)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [hl]
  symm
  unfold weighted localDensity
  dsimp only
  by_cases hx : coordinates h (x,y.2) ∈ (D.patch i j y.1).dom
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, map_smul,
      _root_.smul_apply, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, map_zero]
    rfl

end Coefficients

end FibrePatch

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
