import Papers.WP.Proof.Local.Joint.CanonicalDeck
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints

/-! Actual PSL rigidity on a nonempty open set, using Mathlib's proved
fixed-point classification. No new ordinary source or abstract action. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.IntrinsicLift
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint Matrix

theorem psl_eq_one_of_fix_open (g : PSL2) (U : Set ℍ) (hU : IsOpen U) (hn : U.Nonempty)
    (hfix : ∀z∈U,g • z=z) : g=1 := by
  by_contra hg
  obtain ⟨M,rfl⟩:=QuotientGroup.mk_surjective g
  have hM : M∉Subgroup.center SL(2,ℝ) := fun hm=>hg ((QuotientGroup.eq_one_iff M).mpr hm)
  let m : GL (Fin 2) ℝ:=SpecialLinearGroup.mapGL ℝ M
  have hmGL : m=SpecialLinearGroup.toGL M := by
    ext i j
    rfl
  have hm : m∉Subgroup.center (GL (Fin 2) ℝ) := by
    rw [hmGL,SpecialLinearGroup.toGL_mem_center_iff]
    exact hM
  have hp : 0 < m.val.det := by
    change 0<((SpecialLinearGroup.mapGL ℝ M).val).det
    rw [←GeneralLinearGroup.val_det_apply,SpecialLinearGroup.det_mapGL]
    norm_num
  have hfixGL (z : ℍ) (hz : z∈U) : m • z=z := hfix z hz
  obtain ⟨z0,hz0⟩:=hn
  have hell:=UpperHalfPlane.isElliptic_of_exists_smul_eq_self hp hm ⟨z0,hfixGL z0 hz0⟩
  have hz0F:=(UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hp hell).mp (hfixGL z0 hz0)
  have hsame (z : ℍ) (hz : z∈U) : z=z0 :=
    ((UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hp hell).mp (hfixGL z hz)).trans hz0F.symm
  have he : ((↑):ℍ→ℂ) '' U={(z0 : ℂ)} := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact congrArg (fun x:ℍ=>(x:ℂ)) (hsame w hw)
    · intro hz
      exact ⟨z0,hz0,(Set.mem_singleton_iff.mp hz).symm⟩
  have ho:=UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU
  rw [he] at ho
  exact not_isOpen_singleton (z0:ℂ) ho

theorem psl_eq_of_agree_open (g h : PSL2) (U : Set ℍ) (hU : IsOpen U) (hn : U.Nonempty)
    (he : ∀z∈U,g • z=h • z) : g=h := by
  have hx : h⁻¹*g=1 := psl_eq_one_of_fix_open (h⁻¹*g) U hU hn (fun z hz=>by
    rw [mul_smul,he z hz,inv_smul_smul])
  exact (inv_mul_eq_one.mp hx).symm

end WP.V5.IntrinsicLift
