import Papers.WP.Proof.Local.CoreEndsDictionary.CuspClasses
import Papers.WP.Proof.Geometry.ActualParabolicRoot
import Papers.WP.Proof.Geometry.CuspClassDeformations

/-! Construct the complete PSL peripheral system from the actual COMPLETE
native primitive parabolic catalogue, with the SAME given coherent lift. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.CutComponentFamily
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CoreEndsDictionary
open WP.Geometry.HyperbolicCusps
variable (Gamma:SurfaceGroup) (l:SL2Lift (Deck Gamma))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {a:ℕ}
  (beta:Fin a≃ParabolicCuspClass l.group)

private theorem parabolic_ne_identity (g:PSL2) (hg:IsParabolicPSL g) : g≠1 := by
  intro he
  obtain ⟨A,hA,hp⟩:=hg
  have hc:A∈Subgroup.center SL(2,ℝ):=(QuotientGroup.eq_one_iff A).mp (hA.trans he)
  obtain ⟨r,_hr,hr⟩:=Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  exact hp.1 ⟨r,hr⟩

omit [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] in
private theorem parabolic_native_power (d:l.group) (hd:d≠1)
    (ht:|Matrix.trace (d:SL(2,ℝ)).val|=2) (m:ℤ) (hm:m≠0) :
    IsParabolicPSL (l.equivalence (d^m):PSL2) := by
  cases m with
  | ofNat n =>
    have hn:n≠0:=by intro hn;apply hm;subst n;rfl
    have hp:(d:SL(2,ℝ)).val.IsParabolic:=lift_matrix_parabolic Gamma l d hd ht
    have hGL:Matrix.GeneralLinearGroup.IsParabolic (d:SL(2,ℝ)).toGL:=hp
    refine ⟨(d:SL(2,ℝ))^n,?_,hGL.pow hn⟩
    simpa only [Subgroup.coe_zpow,Subgroup.coe_pow,zpow_natCast,Int.ofNat_eq_natCast] using (l.projects (d^(n:ℤ)))
  | negSucc n =>
    have ht':|Matrix.trace (d⁻¹:SL(2,ℝ)).val|=2:=by
      simpa only [Subgroup.coe_inv,WP.Geometry.HyperbolicModel.Axial.Uniqueness.trace_inv] using ht
    have hp:(d⁻¹:SL(2,ℝ)).val.IsParabolic:=lift_matrix_parabolic Gamma l _ (inv_ne_one.mpr hd) ht'
    have hGL:Matrix.GeneralLinearGroup.IsParabolic (d⁻¹:SL(2,ℝ)).toGL:=hp
    refine ⟨(d⁻¹:SL(2,ℝ))^(n+1),?_,hGL.pow (by omega)⟩
    simpa only [Subgroup.coe_zpow,Subgroup.coe_pow,Subgroup.coe_inv,zpow_negSucc,inv_pow] using
      (l.projects (d^(Int.negSucc n)))

def nativePeripheralGenerator (i:Fin a) : Deck Gamma :=
  l.equivalence (cuspClassPrimitive l.group (beta i)).val

/-- Complete ACTUAL cusp generators, not an assumed peripheral record. -/
def nativePeripheral : PeripheralSystem Gamma a where
  generator:=nativePeripheralGenerator Gamma l beta
  parabolic i:= (lift_parabolic_iff Gamma l _ (cuspClassPrimitive _ _).property.1).mpr
    (cuspClassPrimitive _ _).property.2.1
  primitive i:=(primitive_lift_iff Gamma l _).mpr
    ⟨(cuspClassPrimitive _ _).property.1,(cuspClassPrimitive _ _).property.2.2⟩
  distinct i j hij:=by
    rintro ⟨b,hb⟩
    apply hij
    apply beta.injective
    rw [←Quotient.out_eq (beta i),←Quotient.out_eq (beta j)]
    apply (parabolicCuspClass_eq_iff l.group _ _).mpr
    refine ⟨l.equivalence.symm b,?_⟩
    rcases hb with he|he
    · left
      apply l.equivalence.injective
      simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply,nativePeripheralGenerator,cuspClassPrimitive] using he
    · right
      apply l.equivalence.injective
      simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply,nativePeripheralGenerator,cuspClassPrimitive] using he
  complete b:=by
    constructor
    · intro hb
      let x:=l.equivalence.symm b
      have hx:x≠1:=by
        intro he
        have hb1:b=1:=(l.equivalence.apply_symm_apply b).symm.trans
          ((congrArg l.equivalence he).trans (map_one l.equivalence))
        exact parabolic_ne_identity _ hb (congrArg Subtype.val hb1)
      have ht:|Matrix.trace (x:SL(2,ℝ)).val|=2:=by
        apply (lift_parabolic_iff Gamma l x hx).mp
        simpa only [x,MulEquiv.apply_symm_apply] using hb
      obtain ⟨d,m,hm,hroot,htrace,hprim,_hc⟩:=exists_actual_parabolic_root l.group x hx ht
      have hd:d≠1:=by intro he;rw [he,one_pow] at hroot;exact hx hroot
      let dp:primitiveParabolics l.group:=⟨d,hd,htrace,hprim⟩
      let c:ParabolicCuspClass l.group:=Quotient.mk _ dp
      let i:=beta.symm c
      have he:(Quotient.mk _ (cuspClassPrimitive l.group (beta i)):ParabolicCuspClass l.group)=
          Quotient.mk _ dp:=by
            change (Quotient.mk _ (Quotient.out (beta i)):ParabolicCuspClass l.group)=c
            exact (Quotient.out_eq (beta i)).trans (beta.apply_symm_apply c)
      obtain ⟨w,hw|hw⟩:=(parabolicCuspClass_eq_iff l.group _ _).mp he
      · refine ⟨i,l.equivalence w,(m:ℤ),by omega,?_⟩
        have hp:b=l.equivalence (d^m):=by
          rw [←hroot];exact (l.equivalence.apply_symm_apply b).symm
        change d=_ at hw
        rw [hp,hw]
        simp only [map_pow,map_mul,map_inv,nativePeripheralGenerator,zpow_natCast,conj_pow]
      · refine ⟨i,l.equivalence w,-(m:ℤ),by omega,?_⟩
        have hp:b=l.equivalence (d^m):=by
          rw [←hroot];exact (l.equivalence.apply_symm_apply b).symm
        change d=_ at hw
        rw [hp,hw]
        simp only [map_pow,map_mul,map_inv,nativePeripheralGenerator,zpow_neg,zpow_natCast,conj_pow,inv_pow]
    · rintro ⟨i,w,m,hm,he⟩
      let d: l.group:=(cuspClassPrimitive l.group (beta i)).val
      have hp:=parabolic_native_power Gamma l d (cuspClassPrimitive _ _).property.1
        (cuspClassPrimitive _ _).property.2.1 m hm
      rw [he]
      have hePow : ((nativePeripheralGenerator Gamma l beta i)^m:Deck Gamma)=l.equivalence (d^m):=by
        simp only [nativePeripheralGenerator,d,map_zpow]
      rw [hePow]
      obtain ⟨A,hA,hApar⟩:=hp
      obtain ⟨M,hM⟩:=QuotientGroup.mk_surjective (w:PSL2)
      refine ⟨M*A*M⁻¹,?_,?_⟩
      · simp only [QuotientGroup.mk_mul,QuotientGroup.mk_inv,hA,hM,Subgroup.coe_mul,Subgroup.coe_inv]
      · have out:=(Matrix.isParabolic_conj_iff (g:=M.toGL) (m:=A.val)).mpr hApar
        rw [←Matrix.coe_units_inv] at out
        exact out
/-- Every original cusp label is the SAME complete native class. -/
theorem nativePeripheral_class (i:Fin a) :
    peripheralCuspClass Gamma l (nativePeripheral Gamma l beta) i=beta i := by
  change (Quotient.mk _ (peripheralPrimitive Gamma l (nativePeripheral Gamma l beta) i):
      ParabolicCuspClass l.group)=beta i
  have he:peripheralPrimitive Gamma l (nativePeripheral Gamma l beta) i=
      cuspClassPrimitive l.group (beta i):=by
    apply Subtype.ext
    exact l.equivalence.symm_apply_apply _
  rw [he]
  exact Quotient.out_eq _
end WP.V5.CutComponentFamily
