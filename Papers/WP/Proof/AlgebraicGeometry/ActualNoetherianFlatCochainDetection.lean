import Papers.WP.Proof.AlgebraicGeometry.ActualFlatCochainScalarExact
import Papers.WP.Proof.AlgebraicGeometry.ActualFractionTensorBoundaries
import Papers.WP.Proof.AlgebraicGeometry.ActualQuotientCyclicCoefficientSequence
import Mathlib.RingTheory.Noetherian.Basic

/-! Acyclicity of a flat cochain complex over a Noetherian ring can be
detected on all residue fields, without finiteness assumptions on its terms
or on its cohomology. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] (C : CochainComplex (ModuleCat R) ℕ)

private abbrev d (n : ℕ) := (C.d n (n + 1)).hom

private theorem quotientMul_rTensor {I : Ideal R} (a : R) (n : ℕ)
    (x : (R ⧸ I) ⊗[R] C.X n) :
    (a • (LinearMap.id : (R ⧸ I) →ₗ[R] R ⧸ I)).rTensor (C.X n) x =
      (Ideal.Quotient.mk I a) • x := by
  induction x using TensorProduct.inductionOn with
  | tmul b y => rfl
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

private theorem cancelBaseChange_d (I : Ideal R) [I.IsPrime] (n : ℕ)
    (x : I.ResidueField ⊗[R ⧸ I] ((R ⧸ I) ⊗[R] C.X n)) :
    (d C n).lTensor I.ResidueField
        (AlgebraTensorModule.cancelBaseChange R (R ⧸ I) I.ResidueField _ _ x) =
      AlgebraTensorModule.cancelBaseChange R (R ⧸ I) I.ResidueField _ _
        (((d C n).baseChange (R ⧸ I)).lTensor I.ResidueField x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b y =>
    induction y using TensorProduct.inductionOn with
    | tmul c z => rfl
    | add x y hx hy =>
      simp only [tmul_add, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

set_option maxHeartbeats 1150000 in
-- Fraction-field boundaries have original denominators, then the exact cyclic quotient removes them.
private theorem actualCochainScalarExact_primeQuotient
    (hFlat : ∀ n, Module.Flat R (C.X n)) (I : Ideal R) [I.IsPrime]
    (hK : actualCochainScalarExact C I.ResidueField)
    (hInd : ∀ J : Ideal R, I < J → actualCochainScalarExact C (R ⧸ J)) :
    actualCochainScalarExact C (R ⧸ I) := by
  let D := R ⧸ I
  let K := I.ResidueField
  let e (n : ℕ) := AlgebraTensorModule.cancelBaseChange R D K K (C.X n)
  have he (n : ℕ) (x : K ⊗[D] (D ⊗[R] C.X n)) :
      (d C n).lTensor K (e n x) = e (n + 1) (((d C n).baseChange D).lTensor K x) :=
    cancelBaseChange_d C I n x
  have hm (a : R) (ha : Ideal.Quotient.mk I a ≠ 0) :
      Function.Injective (a • (LinearMap.id : D →ₗ[R] D)) := by
    intro x y h
    exact mul_left_cancel₀ ha h
  have hM (n : ℕ) (a : R) (ha : Ideal.Quotient.mk I a ≠ 0) :
      Function.Injective (fun x : D ⊗[R] C.X n => (Ideal.Quotient.mk I a) • x) := by
    let : Module.Flat R (C.X n) := hFlat n
    intro x y hxy
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := C.X n) _ (hm a ha)
    exact (quotientMul_rTensor C a n x).trans
      (hxy.trans (quotientMul_rTensor C a n y).symm)
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    change (d C 0).lTensor D z = 0 at hz
    have hzK : (1 : K) ⊗ₜ[D] z = 0 := by
      apply (e 0).injective
      apply hK.1
      rw [he, LinearMap.lTensor_tmul]
      change e 1 ((1 : K) ⊗ₜ[D] (d C 0).lTensor D z) = _
      simp only [hz, tmul_zero, map_zero]
    obtain ⟨a,ha,haz⟩ := actualFractionTensor_exists_smul_eq_zero hzK
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact hM 0 b ha (haz.trans (smul_zero _).symm)
  · intro n z
    constructor
    · intro hz
      have hzK : (d C (n + 1)).lTensor K (e (n + 1) ((1 : K) ⊗ₜ[D] z)) = 0 := by
        rw [he, LinearMap.lTensor_tmul]
        change e (n + 2) ((1 : K) ⊗ₜ[D] (d C (n + 1)).lTensor D z) = 0
        rw [hz, tmul_zero, map_zero]
      obtain ⟨x,hx⟩ := (hK.2 n _).mp hzK
      have hx' : ((d C n).baseChange D).lTensor K ((e n).symm x) = (1 : K) ⊗ₜ[D] z := by
        apply (e (n + 1)).injective
        rw [← he, LinearEquiv.apply_symm_apply, hx]
      obtain ⟨a,ha,w,hw⟩ := actualFractionTensor_exists_smul_boundary
        ((d C n).baseChange D) z ((e n).symm x) hx'
      obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨_,L,_,p,_,hL,_,hbL,_,hp,_,hMul⟩ := actualQuotientCyclicCoefficientSequence I b
      have hb : b ∉ I := fun hh => ha (Ideal.Quotient.eq_zero_iff_mem.mpr hh)
      have hLt : I < L := lt_of_le_of_ne hL (fun hEq => hb (hEq.symm ▸ hbL))
      apply actualCochainScalar_boundary_of_shortExact C _ p hFlat (hm b ha) hp hMul
        (hInd L hLt) n z w
      rw [quotientMul_rTensor]
      exact hw
    · rintro ⟨w,rfl⟩
      change (((d C (n + 1)).lTensor D).comp ((d C n).lTensor D)) w = 0
      rw [← LinearMap.lTensor_comp, show (d C (n + 1)).comp (d C n) = 0 from
        congrArg ModuleCat.Hom.hom (C.d_comp_d n (n + 1) (n + 2))]
      simp

set_option maxHeartbeats 1000000 in
-- Noetherian induction reduces the first possibly bad cyclic quotient to a prime quotient.
/-- Over a Noetherian ring, all cyclic quotients preserve exactness of a
flat cochain complex that is exact after tensoring every residue field. -/
theorem actualCochainScalarExact_quotient_of_primeFibres [IsNoetherianRing R]
    (hFlat : ∀ n, Module.Flat R (C.X n))
    (h : ∀ (I : Ideal R) [I.IsPrime], actualCochainScalarExact C I.ResidueField)
    (I : Ideal R) : actualCochainScalarExact C (R ⧸ I) := by
  classical
  let hW : WellFoundedGT (Ideal R) := IsNoetherian.wf (inferInstance : IsNoetherian R R)
  induction I using hW.induction with
  | ind I ih =>
    by_cases hTop : I = ⊤
    · let : Subsingleton (R ⧸ I) := ⟨fun x y => by
        obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
        have hZero (t : R) : Ideal.Quotient.mk I t = 0 := by
          apply Ideal.Quotient.eq_zero_iff_mem.mpr
          rw [hTop]
          trivial
        rw [hZero a, hZero b]⟩
      exact ⟨fun {_ _} _ => Subsingleton.elim _ _, fun n x =>
        ⟨fun _ => ⟨0,Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩⟩
    by_contra hBad
    let : I.IsPrime := by
      refine ⟨hTop, ?_⟩
      intro a b hab
      by_cases ha : a ∈ I
      · exact Or.inl ha
      by_cases hb : b ∈ I
      · exact Or.inr hb
      exfalso
      obtain ⟨J,L,i,p,hJ,hL,hbJ,haL,hi,hp,hx,_⟩ := actualQuotientCyclicCoefficientSequence I a
      have hJ' : I < J := lt_of_le_of_ne hJ (fun e => hb (e.symm ▸ hbJ b hab))
      have hL' : I < L := lt_of_le_of_ne hL (fun e => ha (e.symm ▸ haL))
      exact hBad (actualCochainScalarExact_of_shortExact C i p hFlat hi hp hx
        (ih J hJ') (ih L hL'))
    exact hBad (actualCochainScalarExact_primeQuotient C hFlat I (h I) ih)

set_option maxHeartbeats 850000 in
-- Tensoring with the bottom quotient is transported back to the untouched original complex.
/-- A complex of flat modules over a Noetherian ring is exact in every
degree if the actual residue tensor complexes are exact in every degree. -/
theorem actualFlatCochainExact_of_primeFibres [IsNoetherianRing R]
    (hFlat : ∀ n, Module.Flat R (C.X n))
    (h : ∀ (I : Ideal R) [I.IsPrime], actualCochainScalarExact C I.ResidueField) :
    Function.Injective (d C 0) ∧ ∀ n, Function.Exact (d C n) (d C (n + 1)) := by
  let I : Ideal R := ⊥
  have hI := actualCochainScalarExact_quotient_of_primeFibres C hFlat h I
  let uEv : (R ⧸ I) ≃ₗ[R] R := (⊥ : Submodule R R).quotEquivOfEqBot rfl
  let e (n : ℕ) : (R ⧸ I) ⊗[R] C.X n ≃ₗ[R] C.X n :=
    TensorProduct.congr uEv (LinearEquiv.refl R (C.X n)) ≪≫ₗ TensorProduct.lid R (C.X n)
  have he (n : ℕ) (z : (R ⧸ I) ⊗[R] C.X n) :
      e (n + 1) ((d C n).lTensor (R ⧸ I) z) = d C n (e n z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a x => exact ((d C n).map_smul (uEv a) x).symm
    | add x y hx hy => simp only [map_add, hx, hy]
  constructor
  · intro x y hxy
    apply (e 0).symm.injective
    apply hI.1
    apply (e 1).injective
    simpa only [he, LinearEquiv.apply_symm_apply] using hxy
  · intro n z
    constructor
    · intro hz
      have hz' : (d C (n + 1)).lTensor (R ⧸ I) ((e (n + 1)).symm z) = 0 := by
        apply (e (n + 2)).injective
        simpa only [he, LinearEquiv.apply_symm_apply, map_zero] using hz
      obtain ⟨w,hw⟩ := (hI.2 n _).mp hz'
      refine ⟨e n w, ?_⟩
      rw [← he, hw, LinearEquiv.apply_symm_apply]
    · rintro ⟨w,rfl⟩
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom
        (C.d_comp_d n (n + 1) (n + 2))) w

end WP.AlgebraicGeometry
