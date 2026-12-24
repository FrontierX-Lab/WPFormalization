import Papers.WP.Proof.Local.IntrinsicLift.Rigidity

/-! Actual PSL2 elements are determined by their values at two distinct interior
points. This is the precise rigidity needed for the existing side gluings. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.SideDevelopment
open WP.V5.Local Matrix

theorem psl_eq_one_of_fix_two (g : PSL2) (z w : ℍ) (hne : z ≠ w)
    (hz : g • z = z) (hw : g • w = w) : g = 1 := by
  by_contra hg
  obtain ⟨M,rfl⟩ := QuotientGroup.mk_surjective g
  have hM : M ∉ Subgroup.center SL(2,ℝ) := fun hm =>
    hg ((QuotientGroup.eq_one_iff M).mpr hm)
  let m : GL (Fin 2) ℝ := SpecialLinearGroup.mapGL ℝ M
  have hmGL : m = SpecialLinearGroup.toGL M := by ext i j; rfl
  have hm : m ∉ Subgroup.center (GL (Fin 2) ℝ) := by
    rw [hmGL,SpecialLinearGroup.toGL_mem_center_iff]
    exact hM
  have hp : 0 < m.val.det := by
    change 0 < ((SpecialLinearGroup.mapGL ℝ M).val).det
    rw [←GeneralLinearGroup.val_det_apply,SpecialLinearGroup.det_mapGL]
    norm_num
  have hz' : m • z = z := hz
  have hw' : m • w = w := hw
  have hell := UpperHalfPlane.isElliptic_of_exists_smul_eq_self hp hm ⟨z,hz'⟩
  exact hne (((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hp hell).mp hz').trans
    ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hp hell).mp hw').symm)

theorem psl_eq_of_agree_two (g h : PSL2) (z w : ℍ) (hne : z ≠ w)
    (hz : g • z = h • z) (hw : g • w = h • w) : g = h := by
  have he : h⁻¹*g = 1 := psl_eq_one_of_fix_two (h⁻¹*g) z w hne
    (by rw [mul_smul,hz,inv_smul_smul])
    (by rw [mul_smul,hw,inv_smul_smul])
  exact (inv_mul_eq_one.mp he).symm

end WP.V5.Brownian.BC.SideDevelopment
