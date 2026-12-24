import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativePartition

/-! Transport the weighted Hessian term from one fibre chart to another. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {ι : Type} [Fintype ι] {J : E →L[ℝ] E} {x : E}

namespace Cover

variable (C : Cover ι J x) (f : Field C) (A : Curvature C) (u v : E)

theorem transport (i j : ι) :
    (∫ z, C.fromDisk f A u v i j z) = ∫ z, C.toDisk f A u v j i z := by
  let T := C.change i j
  have hd (z) (hz : z ∈ T.coord.source) := ((T.hol z hz).restrictScalars ℝ).hasFDerivAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (C.outside f A u v i j),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (C.outside' f A u v i j),
    integral_target_eq_integral_abs_det_fderiv_smul volume hd]
  apply setIntegral_congr_fun T.coord.open_source.measurableSet
  intro z hz
  have he : C.weight i i * f.val i =ᶠ[𝓝 (x, z)] (C.weight j i * f.val j) ∘ T.F :=
    (C.move _ _ z hz).2.mul (f.agree _ _ z hz)
  change C.fromDisk f A u v i j z = |(fderiv ℝ T.coord z).det| •
    C.toDisk f A u v j i (T.coord z)
  rw [fromDisk, toDisk, T.wedge_change hz (f := C.weight i i * f.val i)
    (g := C.weight j i * f.val j) ((C.smooth _ _).mul (f.smooth _))
    ((C.smooth _ _).mul (f.smooth _)) he (A.agree _ _ z hz) u v,
    (C.move i j z hz).1, (C.change i j).fibre z hz, smul_eq_mul]
  ring

theorem fromDisk_int (i j : ι) : Integrable (C.fromDisk f A u v i j) := by
  have hf : Test (C.weight i i * f.val i) :=
    ⟨(C.smooth _ _).mul (f.smooth _), (C.compact i).mul_right⟩
  have hw := test u v hf (A.closed i)
  exact integrable x ((C.smooth i j).mul hw.smooth).continuous hw.compact.mul_left

theorem toDisk_int (i j : ι) : Integrable (C.toDisk f A u v i j) := by
  have hw := Relative.smooth u v ((C.smooth i j).mul (f.smooth i)) (A.closed i)
  exact integrable x ((C.smooth i i).mul hw).continuous (C.compact i).mul_right

end Cover

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
