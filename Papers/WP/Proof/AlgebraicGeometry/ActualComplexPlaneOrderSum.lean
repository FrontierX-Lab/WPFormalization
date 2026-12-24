import Papers.WP.Proof.AlgebraicGeometry.ActualComplexPlaneRegular
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionIntegral

/-! The total integral of curvature is the sum of the signed orders. -/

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


open Radial
variable {L : OpenComplexLineFrames S}


variable {P} (B : Divisor P L) (D : OpenComplexLineConnection S L)

namespace Divisor
def differential : Differential C where
  val i z := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)).symm (B.form D i z)
  smooth i := (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := ℂ) (F := ℝ) (0 : Fin 1)).symm.toLinearIsometry.toContinuousLinearMap
      |>.contDiff.comp
      (B.smooth_form D i)
  agree i j z hz := by
    rw [B.form_change D i j z hz]
    ext v
    rfl

theorem curl_eq (i : ι) (z : ℂ) :
    extDeriv (B.form D i) z ![1,Complex.I] = curl ((B.differential D).val i) z := by
  rw [extDeriv_apply ((B.smooth_form D i).differentiable (by simp) z),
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


theorem local_count (i : ι) :
    (∫ z, C.weight i i z * curl ((B.differential D).val i) z) =
      (∫ z, C.weight i i z * P.pull D.curvature i z ![1,Complex.I]) - (B.order i : ℝ) := by
  have hk := unit_mass (cutoff (B.pos i))
  have he : (B.order i : ℝ) =
      ∫ z, (B.order i : ℝ) * kernel (cutoff (B.pos i)) z := by
    rw [integral_const_mul,hk.2,mul_one]
  rw [he,← MeasureTheory.integral_sub (P.integrable D.curvature i) (hk.1.const_mul _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← B.curl_eq D, form, regular_curl (B.pos i) _
    (P.connection_smooth D i).contDiffAt (B.smooth i).contDiffAt (B.live i z),
    P.connection_curvature D,mul_sub]
  by_cases ho : B.order i = 0
  · simp [ho]
  by_cases h : ‖z‖ ≤ B.radius i
  · simp only [B.full i ho z h,one_mul]
  · simp [outside (cutoff (B.pos i)) (not_le.mp h)]

theorem degree_eq_sum : P.degree D = ∑ i, (B.order i : ℝ) := by
  have h := C.stokes (B.differential D)
  unfold Cover.integral at h
  simp_rw [B.local_count D] at h
  rw [Finset.sum_sub_distrib] at h
  exact sub_eq_zero.mp h

end Divisor

end Parametrization

end Plane

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
