import Papers.WP.Proof.Geometry.FubiniStudyCovariant
import Papers.WP.Proof.Geometry.FubiniStudyCurvature

noncomputable section
namespace WP.Geometry.FubiniStudy
open Complex ContinuousLinearMap
open scoped ContDiff ComplexConjugate

lemma localCovariantDerivative_twice (s : ℂ → ℂ) (hs : ContDiff ℝ 2 s) (z v w : ℂ) :
    localCovariantDerivative (fun q => localCovariantDerivative s q w) z v=
      fderiv ℝ (fderiv ℝ s) z v w+
      (connectionCoeff z*w*fderiv ℝ s z v+s z*w*fderiv ℝ connectionCoeff z v)+
      connectionCoeff z*v*(fderiv ℝ s z w+connectionCoeff z*w*s z) := by
  have hds : DifferentiableAt ℝ (fderiv ℝ s) z :=
    (hs.fderiv_right (m:=1) (by norm_num)).differentiable one_ne_zero z
  have hs' := hs.differentiable (by norm_num) z
  have hc := (connectionCoeff_hasFDerivAt z).differentiableAt
  have hh := ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp z hds.hasFDerivAt).add
    ((hc.hasFDerivAt.mul_const w).mul hs'.hasFDerivAt)
  have hh' : HasFDerivAt (fun q => localCovariantDerivative s q w)
      ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ s) z)+
        (connectionCoeff z*w) • fderiv ℝ s z+
          s z • (w • fderiv ℝ connectionCoeff z)) z := by
    convert hh using 1
    · funext q; rfl
    · module
  change fderiv ℝ (fun q => localCovariantDerivative s q w) z v+_= _
  rw [hh'.fderiv]
  simp only [add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply,smul_eq_mul,localCovariantDerivative]
  ring

/-- Curvature is the actual commutator of the local differential operators on
C² sections, with constant coordinate vector fields. -/
lemma localCovariantDerivative_commutator (s : ℂ → ℂ) (hs : ContDiff ℝ 2 s) (z v w : ℂ) :
    localCovariantDerivative (fun q => localCovariantDerivative s q w) z v-
      localCovariantDerivative (fun q => localCovariantDerivative s q v) z w=
        extDeriv connectionForm z ![v,w]*s z := by
  rw [localCovariantDerivative_twice s hs z v w,localCovariantDerivative_twice s hs z w v]
  rw [(hs.contDiffAt.isSymmSndFDerivAt (by simp)).eq v w]
  rw [extDeriv_connectionForm,(connectionCoeff_hasFDerivAt z).fderiv]
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,smul_apply,sub_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearEquiv.coe_coe,Complex.conjCLE_apply,
    smul_eq_mul,denominator_complex]
  ring

end WP.Geometry.FubiniStudy
