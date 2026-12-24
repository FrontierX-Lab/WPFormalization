import Papers.WP.Proof.Spectral.Funnel.PeripheralClasses.MixedTwoCuspPeripheral
import Papers.WP.Proof.Spectral.Funnel.ConjugateExponent.ActualConjugateExponent

/-! An actual PSL conjugator carries the complete primitive parabolic
catalogue. Parabolicity itself is proved invariant by Mathlib's matrix theorem;
no cusp-count or parabolic-completeness result is assumed for the target. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MixedPeripheralProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Spectral.ConjugateExponentProof
open scoped UpperHalfPlane MatrixGroups

lemma parabolic_conjugate (C g : PSL2) (hg : IsParabolicPSL g) :
    IsParabolicPSL (C*g*C⁻¹) := by
  obtain ⟨A,rfl,hA⟩ := hg
  obtain ⟨M,rfl⟩ := QuotientGroup.mk_surjective C
  refine ⟨M*A*M⁻¹,rfl,?_⟩
  have h := (Matrix.isParabolic_conj_iff (g:=M.toGL) (m:=A.val)).mpr hA
  rw [←Matrix.coe_units_inv] at h
  exact h

lemma parabolic_conjugate_iff (C g : PSL2) :
    IsParabolicPSL (C*g*C⁻¹) ↔ IsParabolicPSL g := by
  constructor
  · intro hg
    have h := parabolic_conjugate C⁻¹ (C*g*C⁻¹) hg
    have he : C⁻¹*(C*g*C⁻¹)*(C⁻¹)⁻¹=g := by group
    rwa [he] at h
  · exact parabolic_conjugate C g

def conjugatePeripheralSystem {Gamma Lambda : SurfaceGroup} {n : ℕ}
    (P : PeripheralSystem Gamma n) (C : PSL2)
    (hC : Gamma.val.group.map (MulAut.conj C).toMonoidHom=Lambda.val.group) :
    PeripheralSystem Lambda n := by
  let e := conjugateDeckEquiv Gamma Lambda C hC
  have hpar (a : Deck Gamma) : IsParabolicPSL (e a : PSL2) ↔ IsParabolicPSL (a:PSL2) := by
    rw [conjugateDeckEquiv_coe]
    exact parabolic_conjugate_iff C a
  refine { generator := (fun i=>e (P.generator i))
           parabolic := (fun i=>(hpar (P.generator i)).mpr (P.parabolic i))
           primitive := ?_
           distinct := ?_
           complete := ?_ }
  · intro i
    constructor
    · intro h
      apply (P.primitive i).1
      apply e.injective
      simpa only [map_one] using h
    · intro b m hm h
      apply (P.primitive i).2 (e.symm b) m hm
      apply e.injective
      simpa only [map_pow,e.apply_symm_apply] using h
  · intro i j hij
    rintro ⟨b,h|h⟩
    · apply P.distinct i j hij
      refine ⟨e.symm b,Or.inl ?_⟩
      simpa only [map_mul,map_inv,e.symm_apply_apply] using congrArg e.symm h
    · apply P.distinct i j hij
      refine ⟨e.symm b,Or.inr ?_⟩
      simpa only [map_mul,map_inv,e.symm_apply_apply] using congrArg e.symm h
  · intro a
    have ha : IsParabolicPSL (a:PSL2) ↔ IsParabolicPSL (e.symm a : PSL2) := by
      simpa only [e.apply_symm_apply] using hpar (e.symm a)
    rw [ha,P.complete]
    constructor
    · rintro ⟨j,b,m,hm,he⟩
      refine ⟨j,e b,m,hm,?_⟩
      have h := congrArg e he
      simpa only [map_mul,map_inv,map_zpow,e.apply_symm_apply] using h
    · rintro ⟨j,b,m,hm,he⟩
      refine ⟨j,e.symm b,m,hm,?_⟩
      simpa only [map_mul,map_inv,map_zpow,e.symm_apply_apply] using congrArg e.symm he

end WP.V5.Spectral.MixedPeripheralProof
