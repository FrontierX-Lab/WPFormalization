import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsCatalogue.ParabolicPowers

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.NativePantsCatalogue
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.CoreEndsDictionary WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.MixedPeripheralProof
open scoped UpperHalfPlane MatrixGroups

/-- The prescribed primitive representatives of all actual cusp classes
give the corresponding complete labelled PSL peripheral system. -/
theorem exists_peripheralSystem_of_cusp_representatives
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (n : ℕ) (e : Fin n ≃ ParabolicCuspClass l.group)
    (r : Fin n → primitiveParabolics l.group)
    (hr : ∀ i, (Quotient.mk (parabolicCuspSetoid l.group) (r i) :
      ParabolicCuspClass l.group) = e i) :
    ∃ P : PeripheralSystem Gamma n, ∀ i, P.generator i=l.equivalence (r i).val := by
  refine ⟨{ generator := fun i => l.equivalence (r i).val
            parabolic := fun i => (lift_parabolic_iff Gamma l _ (r i).property.1).mpr (r i).property.2.1
            primitive := fun i => (primitive_lift_iff Gamma l _).mpr ⟨(r i).property.1,(r i).property.2.2⟩
            distinct := ?_
            complete := ?_ },fun _ => rfl⟩
  · intro i j hij
    rintro ⟨b,h | h⟩
    · apply hij
      apply e.injective
      rw [←hr i,←hr j]
      apply (parabolicCuspClass_eq_iff l.group (r i) (r j)).mpr
      exact ⟨l.equivalence.symm b,Or.inl (by
        apply l.equivalence.injective
        simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply] using h)⟩
    · apply hij
      apply e.injective
      rw [←hr i,←hr j]
      apply (parabolicCuspClass_eq_iff l.group (r i) (r j)).mpr
      exact ⟨l.equivalence.symm b,Or.inr (by
        apply l.equivalence.injective
        simpa only [map_mul,map_inv,MulEquiv.apply_symm_apply] using h)⟩
  · intro a
    constructor
    · intro hpar
      let c := l.equivalence.symm a
      have hcne : c ≠ 1 := by
        intro he
        apply parabolic_deck_ne_one Gamma a hpar
        simpa only [c,he,map_one,MulEquiv.apply_symm_apply] using (l.equivalence.apply_symm_apply a).symm
      have hcpar : |Matrix.trace (c : SL(2,ℝ)).val|=2 :=
        (lift_parabolic_iff Gamma l c hcne).mp (by simpa only [c,MulEquiv.apply_symm_apply] using hpar)
      obtain ⟨delta,m,hm,hroot,htrace,hprim,_hcent⟩ :=
        exists_actual_parabolic_root l.group c hcne hcpar
      have hdelta : delta ≠ 1 := by
        intro he
        exact hcne (by simpa only [he,one_pow] using hroot)
      let d : primitiveParabolics l.group := ⟨delta,hdelta,htrace,hprim⟩
      obtain ⟨i,hi⟩ := e.surjective (Quotient.mk (parabolicCuspSetoid l.group) d)
      have hclass : (Quotient.mk (parabolicCuspSetoid l.group) (r i) :
          ParabolicCuspClass l.group) = Quotient.mk (parabolicCuspSetoid l.group) d := (hr i).trans hi
      obtain ⟨b,hb | hb⟩ := (parabolicCuspClass_eq_iff l.group (r i) d).mp hclass
      · refine ⟨i,l.equivalence b,(m:ℤ),by exact_mod_cast (Nat.ne_of_gt hm),?_⟩
        have hc : c=b*(r i).val^(m:ℤ)*b⁻¹ := by
          rw [hroot,show delta=b*(r i).val*b⁻¹ from hb]
          simpa only [MulAut.conj_apply,zpow_natCast] using
            (map_pow (MulAut.conj b) (r i).val m).symm
        calc
          a = l.equivalence c := (l.equivalence.apply_symm_apply a).symm
          _ = _ := by rw [hc,map_mul,map_mul,map_inv,map_zpow]
      · refine ⟨i,l.equivalence b,-(m:ℤ),neg_ne_zero.mpr (by exact_mod_cast (Nat.ne_of_gt hm)),?_⟩
        have hc : c=b*(r i).val^(-(m:ℤ))*b⁻¹ := by
          rw [hroot,show delta=b*(r i).val⁻¹*b⁻¹ from hb]
          simpa only [MulAut.conj_apply,zpow_neg,zpow_natCast,inv_pow] using
            (map_pow (MulAut.conj b) (r i).val⁻¹ m).symm
        calc
          a = l.equivalence c := (l.equivalence.apply_symm_apply a).symm
          _ = _ := by rw [hc,map_mul,map_mul,map_inv,map_zpow]
    · rintro ⟨i,b,k,hk,he⟩
      rw [he]
      exact parabolic_conjugate (b:PSL2) _ (by
        simpa only [map_zpow,Subgroup.coe_zpow] using primitive_parabolic_zpow Gamma l (r i) k hk)

/-- A complete actual labelled PSL system from the cusp-class equivalence. -/
theorem exists_peripheralSystem_of_cusp_equiv
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (n : ℕ) (e : Fin n ≃ ParabolicCuspClass l.group) :
    Nonempty (PeripheralSystem Gamma n) := by
  obtain ⟨P,_⟩ := exists_peripheralSystem_of_cusp_representatives
    Gamma l n e (fun i => Quotient.out (e i)) (fun i => Quotient.out_eq (e i))
  exact ⟨P⟩

/-- The two-class recognition is converted into a full actual system, rather
than treating a numeric cusp count as a labelled peripheral catalogue. -/
theorem exists_peripheralSystem_of_two_actual_cusps
    (Gamma : SurfaceGroup) (l : SL2Lift (Deck Gamma))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hc : Nat.card (ParabolicCuspClass l.group)=2) :
    Nonempty (PeripheralSystem Gamma 2) := by
  let _ : Finite (ParabolicCuspClass l.group) := Nat.finite_of_card_ne_zero (by omega)
  let _ := Fintype.ofFinite (ParabolicCuspClass l.group)
  have hcard : Fintype.card (ParabolicCuspClass l.group)=2 := by
    rw [←Nat.card_eq_fintype_card]
    exact hc
  exact exists_peripheralSystem_of_cusp_equiv Gamma l 2 (Fintype.equivFinOfCardEq hcard).symm

end WP.V5.Stage1.NativePantsCatalogue
