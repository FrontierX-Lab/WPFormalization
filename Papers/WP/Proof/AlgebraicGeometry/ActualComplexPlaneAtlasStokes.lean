import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneParametrization

/-! Pullback along local parametrizations of a fibre in the source charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
namespace FibreIntegral
namespace Plane


variable {ι : Type} [Fintype ι]


open WP.Geometry.Cohomology WP.External.TopPairing
variable {I A : Type} {d : ℕ} {C : Cover ι}
    {S : OpenSmoothChartArrows I A (RealModel d)}


namespace Parametrization

variable (P : Parametrization C S)


def differential (α : S.forms 1) : Differential C where
  val i z := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)).symm (P.pull α i z)
  smooth i := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
      |>.contDiff.comp
      (P.smooth_pull α i)
  agree i j z hz := by
    rw [P.pull_change α i j z hz]
    ext v
    rfl

def integral (β : S.forms 2) : ℝ :=
  C.integral (fun i z => P.pull β i z ![1,Complex.I])

theorem curl_eq (α : S.forms 1) (i : ι) (z : ℂ) :
    P.pull (S.differential 1 α) i z ![1,Complex.I] = curl ((P.differential α).val i) z := by
  rw [P.pull_derivative,extDeriv_apply ((P.smooth_pull α i).differentiable (by simp) z),
    Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul,sub_eq_add_neg,curl]
  have h0 : (0 : Fin 2).removeNth ![(1 : ℂ),Complex.I] = fun _ => Complex.I := by
    funext k
    fin_cases k
    rfl
  have h1 : (1 : Fin 2).removeNth ![(1 : ℂ),Complex.I] = fun _ => 1 := by
    funext k
    fin_cases k
    rfl
  rw [h0,h1]
  rfl

theorem stokes (α : S.forms 1) : P.integral (S.differential 1 α) = 0 := by
  unfold integral
  simp_rw [P.curl_eq]
  exact C.stokes (P.differential α)

theorem integrable (β : S.forms 2) (i : ι) :
    Integrable (fun z => C.weight i i z * P.pull β i z ![1,Complex.I]) := by
  let L := ContinuousAlternatingMap.apply ℝ ℂ ℝ ![(1 : ℂ),Complex.I]
  exact ((C.smooth i i).continuous.mul (L.continuous.comp (P.smooth_pull β i).continuous))
    |>.integrable_of_hasCompactSupport ((C.compact i).mul_right (f' := L ∘ P.pull β i))

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
