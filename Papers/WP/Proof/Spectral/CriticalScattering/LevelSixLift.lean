import Papers.WP.Proof.Spectral.CriticalScattering.LevelSixCofinite
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The actual level-six congruence quotient has a coherent lift fixing
the sign of each integer matrix by its diagonal modulo three. -/

noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Spectral.CriticalScattering

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1.CoherentLift

private abbrev signNormalizedLevelSix : Subgroup SL(2, ℤ) :=
  CongruenceSubgroup.Gamma0 6 ⊓ CongruenceSubgroup.Gamma1 3

private def integerRealMap : SL(2, ℤ) →* SL(2, ℝ) :=
  Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)

private def integerProjectiveMap : SL(2, ℤ) →* PSL2 :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp integerRealMap

private theorem levelSix_lowerLeft_mod_three (A : SL(2, ℤ))
    (hA : A ∈ CongruenceSubgroup.Gamma0 6) : (A 1 0 : ZMod 3) = 0 := by
  have h6 : (6 : ℤ) ∣ A 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp (CongruenceSubgroup.Gamma0_mem.mp hA)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr (dvd_trans (by norm_num) h6)

private theorem reducedDiagonal_sign (a d : ZMod 3) :
    a*d=1 → (a=1 ∧ d=1) ∨ (a=-1 ∧ d=-1) := by
  intro h
  have hsmall : a.val < 3 := ZMod.val_lt a
  have hcases : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 := by omega
  rcases hcases with ha | ha | ha
  · have ha0 : a = 0 := by simpa only [ha,Nat.cast_zero] using (ZMod.natCast_zmod_val a).symm
    simp [ha0] at h
  · have ha1 : a = 1 := by simpa only [ha,Nat.cast_one] using (ZMod.natCast_zmod_val a).symm
    exact Or.inl ⟨ha1,by simpa only [ha1,one_mul] using h⟩
  · have ha2 : a = 2 := by simpa only [ha,Nat.cast_ofNat] using (ZMod.natCast_zmod_val a).symm
    have ha' : a = -1 := ha2.trans (by decide)
    have hd : -d = 1 := by simpa only [ha',neg_mul,one_mul] using h
    exact Or.inr ⟨ha',by simpa only [neg_neg] using congrArg Neg.neg hd⟩

private theorem levelSix_diagonals_sign (A : SL(2, ℤ))
    (hA : A ∈ CongruenceSubgroup.Gamma0 6) :
    ((A 0 0 : ZMod 3)=1 ∧ (A 1 1 : ZMod 3)=1) ∨
      ((A 0 0 : ZMod 3)=-1 ∧ (A 1 1 : ZMod 3)=-1) := by
  have h := congrArg (Int.castRingHom (ZMod 3)) A.property
  simp only [Matrix.det_fin_two, map_sub, map_mul, map_one] at h
  change (A 0 0 : ZMod 3)*(A 1 1 : ZMod 3) - (A 0 1 : ZMod 3)*(A 1 0 : ZMod 3) = 1 at h
  rw [levelSix_lowerLeft_mod_three A hA, mul_zero, sub_zero] at h
  exact reducedDiagonal_sign _ _ h

private theorem integerRealMap_neg (A : SL(2, ℤ)) : integerRealMap (-A) = -integerRealMap A := by
  apply Subtype.ext
  ext i j
  exact Int.cast_neg _

private theorem integerProjectiveMap_neg (A : SL(2, ℤ)) :
    integerProjectiveMap (-A) = integerProjectiveMap A := by
  change (QuotientGroup.mk (integerRealMap (-A)) : PSL2) = QuotientGroup.mk (integerRealMap A)
  have hCenter : (-1 : SL(2, ℝ)) ∈ Subgroup.center (SL(2, ℝ)) := by
    apply Subgroup.mem_center_iff.mpr
    intro B
    apply Subtype.ext
    change B.val * -(1 : Matrix (Fin 2) (Fin 2) ℝ) = -(1 : Matrix (Fin 2) (Fin 2) ℝ) * B.val
    simp
  have hNeg : -(integerRealMap A) = (-1 : SL(2, ℝ)) * integerRealMap A := by
    apply Subtype.ext
    change -(integerRealMap A).val = -(1 : Matrix (Fin 2) (Fin 2) ℝ) * (integerRealMap A).val
    simp
  rw [integerRealMap_neg,hNeg,QuotientGroup.mk_mul,(QuotientGroup.eq_one_iff _).mpr hCenter,one_mul]

private theorem signNormalized_representative (A : SL(2, ℤ))
    (hA : A ∈ CongruenceSubgroup.Gamma0 6) :
    ∃ B : signNormalizedLevelSix, integerProjectiveMap B.val = integerProjectiveMap A := by
  have hc := levelSix_lowerLeft_mod_three A hA
  rcases levelSix_diagonals_sign A hA with h | h
  · refine ⟨⟨A, hA,(CongruenceSubgroup.Gamma1_mem 3 A).mpr ?_⟩,rfl⟩
    exact ⟨h.1,h.2,hc⟩
  · have hA6 : -A ∈ CongruenceSubgroup.Gamma0 6 := by
      apply CongruenceSubgroup.Gamma0_mem.mpr
      change ((-(A 1 0) : ℤ) : ZMod 6) = 0
      rw [Int.cast_neg,CongruenceSubgroup.Gamma0_mem.mp hA,neg_zero]
    have hA3 : -A ∈ CongruenceSubgroup.Gamma1 3 := by
      apply (CongruenceSubgroup.Gamma1_mem 3 (-A)).mpr
      change ((-(A 0 0) : ℤ) : ZMod 3) = 1 ∧ ((-(A 1 1) : ℤ) : ZMod 3) = 1 ∧
        ((-(A 1 0) : ℤ) : ZMod 3) = 0
      simp only [Int.cast_neg,h.1,h.2,hc,neg_neg,neg_zero,and_self]
    exact ⟨⟨-A,hA6,hA3⟩,integerProjectiveMap_neg A⟩

private def projectiveOfNormalized :
    signNormalizedLevelSix →* Deck levelSixCofiniteSurfaceGroup.val :=
  (integerProjectiveMap.comp signNormalizedLevelSix.subtype).codRestrict _
    (fun A => Subgroup.mem_map.mpr ⟨A.val,A.property.1,rfl⟩)

private theorem projectiveOfNormalized_bijective : Function.Bijective projectiveOfNormalized := by
  constructor
  · intro A B he
    have hp := congrArg Subtype.val he
    change (QuotientGroup.mk (integerRealMap A.val) : PSL2) =
      QuotientGroup.mk (integerRealMap B.val) at hp
    rcases WP.V5.Spectral.ActualCuspCountProof.sl_mk_eq_sign
        (integerRealMap A.val) (integerRealMap B.val) hp with h | h
    · apply Subtype.ext
      apply Subtype.ext
      ext i j
      have hij := congrArg (fun C : SL(2, ℝ) => C i j) h
      change ((A.val i j : ℤ) : ℝ) = ((B.val i j : ℤ) : ℝ) at hij
      exact_mod_cast hij
    · have hij := congrArg (fun C : SL(2, ℝ) => C 0 0) h
      change ((A.val 0 0 : ℤ) : ℝ) = -((B.val 0 0 : ℤ) : ℝ) at hij
      have hInt : A.val 0 0 = -(B.val 0 0) := by exact_mod_cast hij
      have hA := (CongruenceSubgroup.Gamma1_mem 3 A.val).mp A.property.2
      have hB := (CongruenceSubgroup.Gamma1_mem 3 B.val).mp B.property.2
      have hh : (A.val 0 0 : ZMod 3) = -(B.val 0 0 : ZMod 3) := by
        rw [hInt,Int.cast_neg]
      rw [hA.1,hB.1] at hh
      exact ((by decide : (1 : ZMod 3) ≠ -1) hh).elim
  · intro A
    obtain ⟨B,hB,he⟩ := Subgroup.mem_map.mp A.property
    have he' : integerProjectiveMap B = A.val := he
    obtain ⟨C,hC⟩ := signNormalized_representative B hB
    exact ⟨C,Subtype.ext (hC.trans he')⟩

/-- The full native level-six projective group is the coherent image of the
sign-normalized integral subgroup. -/
def levelSixCoherentLift : SL2Lift (Deck levelSixCofiniteSurfaceGroup.val) := by
  let e := MulEquiv.ofBijective projectiveOfNormalized projectiveOfNormalized_bijective
  let σ := integerRealMap.comp (signNormalizedLevelSix.subtype.comp e.symm.toMonoidHom)
  refine liftFromHom _ σ ?_
  intro A
  exact congrArg Subtype.val (e.apply_symm_apply A)

end WP.V5.Spectral.CriticalScattering
