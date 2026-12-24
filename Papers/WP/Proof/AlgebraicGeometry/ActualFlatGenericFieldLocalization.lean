import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalFrameDifferentialIdeal
import Papers.WP.Proof.AlgebraicGeometry.ActualGenericMapValuationLift
import Mathlib.RingTheory.Flat.Localization

/-! On a flat generic field-valued point surjective on stalks, the canonical
derivation retains a nonzero value on an original affine coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential TensorProduct
open scoped TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing

namespace WP.AlgebraicGeometry.MarkedCurves

variable {A L : Type} [CommRing A] [Field L] [Algebra A L]

/-- The flat field-valued point that is surjective on stalks is the localization
of the given affine chart at its actual image prime. -/
theorem actualFlatGenericField_localization [Module.Flat A L]
    (hs : (algebraMap A L).SurjectiveOnStalks) :
    IsLocalization.AtPrime L (Ideal.comap (algebraMap A L) ⊥) := by
  let p := Ideal.comap (algebraMap A L) ⊥
  let T := Localization.AtPrime p
  have hu (r : p.primeCompl) : IsUnit (algebraMap A L r) :=
    isUnit_iff_ne_zero.mpr r.property
  let f : T →+* L := IsLocalization.lift hu
  let _ : Algebra T L := f.toAlgebra
  have h (x : A) : algebraMap T L (algebraMap A T x) = algebraMap A L x :=
    IsLocalization.lift_eq hu x
  let _ : IsScalarTower A T L := IsScalarTower.of_algebraMap_eq (fun a => (h a).symm)
  let _ : IsLocalHom (algebraMap T L) := by
    constructor
    intro x hx
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj p.primeCompl x
    have hm : IsUnit (algebraMap A L a) := by
      rw [← h,← he,map_mul,h]
      exact hx.mul (hu b)
    have ha : IsUnit (algebraMap A T a) :=
      (IsLocalization.AtPrime.isUnit_to_map_iff T p a).mpr (isUnit_iff_ne_zero.mp hm)
    rw [← he] at ha
    exact isUnit_of_mul_isUnit_left ha
  let _ : Module.Flat T L :=
    (Module.flat_iff_of_isLocalization T p.primeCompl L).mpr inferInstance
  let _ : Module.FaithfullyFlat T L := Module.FaithfullyFlat.of_flat_of_isLocalHom
  apply (isLocalization_iff p.primeCompl L).mpr
  refine ⟨hu,?_,?_⟩
  · intro z
    obtain ⟨a,b,c,hc,hb,he⟩ :=
      RingHom.surjectiveOnStalks_iff_forall_ideal.mp hs ⊥ bot_ne_top z
    change c ≠ 0 at hc
    refine ⟨⟨a,⟨b,hb⟩⟩,?_⟩
    rw [mul_assoc] at he
    exact (mul_comm _ _).trans (mul_left_cancel₀ hc he)
  · intro x y he
    apply (IsLocalization.eq_iff_exists p.primeCompl T).mp
    apply FaithfulSMul.algebraMap_injective T L
    rw [h,h,he]

variable {R : Type} [CommRing R] [Algebra R A]

private theorem kill_ideal (I : Ideal A) (hi : I.FG) (M : Submonoid A)
    [IsLocalization M L] (h : ∀ a ∈ I, algebraMap A L a = 0) :
    ∃ r : M, ∀ a ∈ I, (r : A) * a = 0 := by
  classical
  obtain ⟨s,rfl⟩ := hi
  have ha : ∀ a ∈ s, algebraMap A L a = 0 :=
    fun a he => h _ (Submodule.subset_span he)
  clear h
  have hs : ∃ r : M, ∀ a ∈ s, (r : A) * a = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp⟩
    | @insert x s hx ih =>
      obtain ⟨r,hr⟩ := ih (fun a h => ha a (Finset.mem_insert_of_mem h))
      have hu := ha x (Finset.mem_insert_self _ _)
      obtain ⟨t,ht⟩ := (IsLocalization.eq_iff_exists M L).mp (hu.trans (map_zero _).symm)
      rw [mul_zero] at ht
      refine ⟨r * t,?_⟩
      intro a he
      rw [Submonoid.coe_mul]
      rcases Finset.mem_insert.mp he with rfl|hmem
      · rw [mul_assoc,ht,mul_zero]
      · rw [mul_comm (r : A), mul_assoc, hr _ hmem,mul_zero]
  obtain ⟨r,hr⟩ := hs
  refine ⟨r,?_⟩
  intro a ha
  induction ha using Submodule.span_induction with
  | mem a ha => exact hr _ ha
  | zero => exact mul_zero _
  | add a b _ _ ha hb => rw [mul_add,ha,hb,add_zero]
  | smul b a _ ha => rw [smul_eq_mul,mul_left_comm,ha,mul_zero]

/-- No flat generic point can annihilate the image of the canonical differential
in a genuine smooth or nodal presentation. -/
theorem actualCanonicalFrameDerivative_nonzeroAtGeneric [Algebra.EssFiniteType R A]
    (C : ActualRelativeAffineCanonicalLine R A) (e : A ≃ₗ[A] C.coefficientModule)
    (M : Submonoid A) [IsLocalization M L] :
    ∃ a, algebraMap A L (actualCanonicalFrameDerivative C e a) ≠ 0 := by
  let δ := actualCanonicalFrameDerivative C e
  by_contra! h
  have hz : actualDifferentialIdeal δ ≤ RingHom.ker (algebraMap A L) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact h a
  obtain ⟨r,hr⟩ := kill_ideal (L := L) _ (actualDifferentialIdeal_fg δ) M (fun a ha => hz ha)
  let f := (r : A) • e.symm.toLinearMap
  have hf : f = 0 := by
    apply C.fundamental_comp_injective (LinearEquiv.refl A A)
    apply LinearMap.ext
    intro ω
    have hm : ω ∈ Submodule.span A (Set.range (D R A)) := by
      rw [span_range_derivation]
      trivial
    change f.comp C.fundamental ω = (0 : C.coefficientModule →ₗ[A] A).comp C.fundamental ω
    induction hm using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨b,rfl⟩ := ha
      exact hr (δ b) (Ideal.subset_span ⟨b,rfl⟩)
    | zero => rw [map_zero,map_zero]
    | add a b _ _ ha hb => rw [map_add,map_add,ha,hb]
    | smul b a _ ha => rw [map_smul,map_smul,ha]
  have hr' : (r : A) * e.symm (e 1) = 0 := DFunLike.congr_fun hf _
  rw [LinearEquiv.symm_apply_apply, mul_one] at hr'
  have hu := IsLocalization.map_units L r
  rw [hr',map_zero] at hu
  exact not_isUnit_zero hu

end WP.AlgebraicGeometry.MarkedCurves
