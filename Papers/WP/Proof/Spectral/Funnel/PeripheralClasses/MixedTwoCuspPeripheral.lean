import Papers.WP.Proof.Local.BorderedWP.Representations
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangCarrierObjects

/-! The genuine mixed021 source has EXACTLY two primitive parabolic
conjugacy classes. This record is CONSTRUCTED from the faithful actual image
and original complete peripheral system, not from numeric cusp metadata. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.MixedPeripheralProof
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Spectral
open scoped UpperHalfPlane

variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val 3} {x : Fin 1→ℝ}
    (rho : BorderedWP.MarkedRepresentation P (carrierBoundaryLengths 2 x))

def mixedDeckEquiv : Deck R.val ≃* Deck (BorderedWP.markedImage rho) :=
  MonoidHom.ofInjective rho.property.faithful

@[simp] lemma mixedDeckEquiv_apply (b : Deck R.val) :
    (mixedDeckEquiv rho b : PSL2)=rho.val.hom b := rfl

lemma carrier021_zero_iff (hx : 0<x 0) (j : Fin 3) :
    carrierBoundaryLengths 2 x j=0 ↔ j.val<2 := by
  fin_cases j
  · change (0:ℝ)=0 ↔ (0:ℕ)<2
    norm_num
  · change (0:ℝ)=0 ↔ (1:ℕ)<2
    norm_num
  · change x 0=0 ↔ (2:ℕ)<2
    constructor
    · intro h
      have hp := hx
      rw [h] at hp
      linarith
    · intro h
      omega

/-- Actual complete two-cusp GROUP catalogue on the represented quotient.
No normalized end-tail charts or geometric end-label assertion is supplied. -/
def mixedTwoCuspPeripheral (hx : 0<x 0) : PeripheralSystem (BorderedWP.markedImage rho) 2 := by
  let e := mixedDeckEquiv rho
  have hzero (i : Fin 2) : carrierBoundaryLengths 2 x (i.castAdd 1)=0 :=
    (carrier021_zero_iff hx (i.castAdd 1)).mpr i.isLt
  refine { generator := (fun i => e (P.generator (i.castAdd 1)))
           parabolic := ?_
           primitive := ?_
           distinct := ?_
           complete := ?_ }
  · intro i
    change IsParabolicPSL (rho.val.hom (P.generator (i.castAdd 1)))
    apply (rho.property.cusps (P.generator (i.castAdd 1))).mpr
    exact ⟨i.castAdd 1,1,1,hzero i,by norm_num,by simp only [one_mul,zpow_one,mul_one,inv_one]⟩
  · intro i
    constructor
    · intro h
      apply (P.primitive (i.castAdd 1)).1
      apply e.injective
      simpa only [map_one] using h
    · intro b m hm h
      apply (P.primitive (i.castAdd 1)).2 (e.symm b) m hm
      apply e.injective
      simpa only [map_pow,e.apply_symm_apply] using h
  · intro i j hij
    have hidx : i.castAdd 1≠j.castAdd 1 := by
      intro h
      apply hij
      apply Fin.ext
      exact congrArg (fun q : Fin 3=>q.val) h
    rintro ⟨b,h|h⟩
    · apply P.distinct (i.castAdd 1) (j.castAdd 1) hidx
      refine ⟨e.symm b,Or.inl ?_⟩
      simpa only [map_mul,map_inv,e.symm_apply_apply] using congrArg e.symm h
    · apply P.distinct (i.castAdd 1) (j.castAdd 1) hidx
      refine ⟨e.symm b,Or.inr ?_⟩
      simpa only [map_mul,map_inv,e.symm_apply_apply] using congrArg e.symm h
  · intro a
    have ha : rho.val.hom (e.symm a)=(a:PSL2) :=
      congrArg (fun q : Deck (BorderedWP.markedImage rho)=>(q:PSL2)) (e.apply_symm_apply a)
    constructor
    · intro hp
      obtain ⟨j,b,m,hj,hm,he⟩ := (rho.property.cusps (e.symm a)).mp (by rw [ha];exact hp)
      let i : Fin 2 := ⟨j.val,(carrier021_zero_iff hx j).mp hj⟩
      have hji : i.castAdd 1=j := Fin.ext rfl
      refine ⟨i,e b,m,hm,?_⟩
      apply e.symm.injective
      simp only [map_mul,map_inv,map_zpow,e.symm_apply_apply]
      rw [hji]
      exact he
    · rintro ⟨j,b,m,hm,he⟩
      rw [←ha]
      apply (rho.property.cusps (e.symm a)).mpr
      refine ⟨j.castAdd 1,e.symm b,m,hzero j,hm,?_⟩
      simpa only [map_mul,map_inv,map_zpow,e.symm_apply_apply] using congrArg e.symm he

end WP.V5.Spectral.MixedPeripheralProof
