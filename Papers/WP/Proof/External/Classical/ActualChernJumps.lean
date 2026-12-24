import Papers.WP.Proof.External.Classical.ActualLocalGaugePotential

/-! Gauge jumps and finite sums of actual marked line curvatures. -/

noncomputable section
set_option autoImplicit false
open ContinuousAlternatingMap Filter
open scoped ContDiff Topology

namespace WP.Geometry.Cohomology

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : OpenSmoothChartArrows ι A E}

open OpenSmoothChartArrows

/-- The real logarithmic gauge term depends only on the frame changes. -/
def lineGaugeJump (M : OpenComplexLineFrames C) (a : A) (x : E) : ModelForm E 1 :=
  realChernCoefficient.compContinuousAlternatingMap (complexLineGaugeForm (M.changeFrame a) x)

def OpenComplexLineConnection.gaugePotential {M : OpenComplexLineFrames C}
    (D : OpenComplexLineConnection C M) :
    LocalGaugePotential C D.curvature (lineGaugeJump M) where
  localForm i x := realChernCoefficient.compContinuousAlternatingMap (D.localForm i x)
  smooth i := by
    let T := ContinuousLinearMap.compContinuousAlternatingMapCLM
      ℝ E ℂ ℝ (Fin 1) realChernCoefficient
    exact T.contDiff.comp_contDiffOn (D.smooth i)
  derivative i x hx := by
    rw [D.curvature_apply i hx]
    have h := ((D.smooth i).contDiffAt ((C.chartOpen i).mem_nhds hx)).differentiableAt (by simp)
    exact extDeriv_compContinuousAlternatingMap realChernCoefficient _ h
  changeLocal a x hx := by
    rw [D.changeLocal a x hx]
    let T := ContinuousLinearMap.compContinuousAlternatingMapCLM
      ℝ E ℂ ℝ (Fin 1) realChernCoefficient
    exact map_add T _ _

theorem exists_gauge_sum {I : Type} (s : Finset I)
    (α : I → C.forms 2) (j : I → A → E → ModelForm E 1)
    (p : ∀ i, LocalGaugePotential C (α i) (j i)) :
    Nonempty (LocalGaugePotential C (∑ i ∈ s, α i) (∑ i ∈ s, j i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    refine ⟨⟨fun _ _ => 0, fun _ => contDiffOn_const, ?_, ?_⟩⟩
    · intro i x _
      simp only [extDeriv, Nat.reduceAdd, ZeroMemClass.coe_zero, Pi.zero_apply,
        fderiv_fun_const]
      exact map_zero (alternatizeUncurryFinCLM ℝ E ℝ)
    · intro a x _
      simp only [Pi.zero_apply, add_zero]
      exact (_root_.map_zero (compContinuousLinearMapCLM (fderiv ℝ (C.arrow a) x))).symm
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact ⟨(p i).add ih.some⟩

theorem exists_weighted_cotangent_potential {n : ℕ} {M : Fin n → OpenComplexLineFrames C}
    (J : ∀ i, OpenComplexLineConnection C (M i)) (r : Fin n → ℝ) :
    Nonempty (LocalGaugePotential C (∑ i, r i • (J i).curvature)
      (∑ i, r i • lineGaugeJump (M i))) :=
  exists_gauge_sum _ _ _ (fun i => (J i).gaugePotential.scale (r i))

end WP.Geometry.Cohomology
