import Papers.WP.Proof.Local.CoreMarking.Marking

/-! Conjugacy classes of nonzero integral powers, with signs retained. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Local.CoreMarking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

def PowerClass {G : Type*} [Group G] (p b : G) : Prop :=
  ∃ (c : G) (m : ℤ), m ≠ 0 ∧ b = c*p^m*c⁻¹

lemma powerClass_equiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (p b : G) :
    PowerClass (e p) (e b) ↔ PowerClass p b := by
  constructor
  · rintro ⟨c,m,hm,he⟩
    refine ⟨e.symm c,m,hm,?_⟩
    simpa only [map_mul,map_inv,map_zpow,MulEquiv.symm_apply_apply] using congrArg e.symm he
  · rintro ⟨c,m,hm,he⟩
    refine ⟨e c,m,hm,?_⟩
    simpa only [map_mul,map_inv,map_zpow] using congrArg e he

lemma powerClass_conjugate {G : Type*} [Group G] (p d b : G) :
    PowerClass (d*p*d⁻¹) b ↔ PowerClass p b := by
  have hpow (m : ℤ) : (d*p*d⁻¹)^m=d*p^m*d⁻¹ := by
    exact (map_zpow (MulAut.conj d) p m).symm
  constructor
  · rintro ⟨c,m,hm,he⟩
    refine ⟨c*d,m,hm,?_⟩
    rw [he,hpow]
    group
  · rintro ⟨c,m,hm,he⟩
    refine ⟨c*d⁻¹,m,hm,?_⟩
    rw [he,hpow]
    group

lemma powerClass_inv {G : Type*} [Group G] (p b : G) :
    PowerClass p⁻¹ b ↔ PowerClass p b := by
  constructor
  · rintro ⟨c,m,hm,he⟩
    exact ⟨c,-m,neg_ne_zero.mpr hm,by simpa only [zpow_neg,inv_zpow] using he⟩
  · rintro ⟨c,m,hm,he⟩
    exact ⟨c,-m,neg_ne_zero.mpr hm,by simpa only [zpow_neg,inv_zpow,inv_inv] using he⟩

lemma powerClass_of_conjugateOrInverse {Gamma : SurfaceGroup} (p q b : Deck Gamma)
    (he : pslConjugateOrInverse p q) : PowerClass q b ↔ PowerClass p b := by
  obtain ⟨c,hc | hc⟩ := he
  · rw [hc]
    exact powerClass_conjugate p c b
  · rw [hc,powerClass_conjugate,powerClass_inv]

end WP.V5.Local.CoreMarking
