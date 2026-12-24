import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingRings

/-! First-order smoothing with a prescribed singular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.UniversalSmoothing
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing

open PencilSlice.AffineLift NodeTensor

variable {A B E D K : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E] [Field K]
    {X Y Z : Scheme.{0}}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K


variable [IsLocalRing A] [IsArtinianRing A]
    (σ : ℂ →+* A) (ρ : A →+* ℂ) (hρ : ρ.comp σ = RingHom.id ℂ)
    (e : A) (he : e ≠ 0) (hm : e ∈ IsLocalRing.maximalIdeal A)
    (hk : ∀ a ∈ IsLocalRing.maximalIdeal A, a * e = 0)
    (hI : IsLocalRing.maximalIdeal A = Ideal.span ({e} : Set A))
local notation "J" => Ideal.span (singleton e : Set A)
local notation "R" => A ⧸ J
local notation "j₀" => sp (Ideal.Quotient.mk (J))

local notation "L" => Spec (CommRingCat.of ℂ)
local notation "U" => Spec (CommRingCat.of R)
local notation "T" => Spec (CommRingCat.of A)

omit [IsLocalRing A] [IsArtinianRing A] in
theorem no_section [Algebra A B] [Algebra A D]
    (b : B →+* ℂ) (g : D →ₐ[A] B) (h : ¬ ∃ u : D →ₐ[A] A, ∀ c, ρ (u c) = b (g c)) :
    ¬ ∃ s : T ⟶ Spec (CommRingCat.of D),
      sp ρ ≫ s = sp b ≫ sp g.toRingHom ∧ s ≫ Spec.algebraMap A D = 𝟙 _ := by
  rintro ⟨s,hs,hs'⟩
  obtain ⟨a,rfl⟩ := Spec.map_surjective s
  have hu : a.hom.comp (algebraMap A D) = RingHom.id A := by
    apply PencilSlice.sp_inj
    rw [PencilSlice.sp_comp]
    exact hs'.trans (Spec.map_id _).symm
  have ht : ρ.comp a.hom = b.comp g.toRingHom := by
    apply PencilSlice.sp_inj
    rw [PencilSlice.sp_comp,PencilSlice.sp_comp]
    exact hs
  exact h ⟨{ toRingHom := a.hom, commutes' := fun z => DFunLike.congr_fun hu z },
    fun c => DFunLike.congr_fun ht c⟩

include hρ he hm hk hI in
set_option maxSynthPendingDepth 8 in
set_option maxHeartbeats 1000000 in
-- Combine the affine chart with a global relation functional and test sections on the quotient.
theorem affine_smoothing (u : L ≅ U) (hu : u.hom ≫ j₀ = sp ρ)
    [IsAffine X] (q : X ⟶ U) [Flat q] [LocallyOfFiniteType q]
    (hn : HasActualNodalFieldFibres q) (z : L ⟶ X) (hz : z ≫ q = u.hom)
    (N : NodeNeighbourhood (q ≫ u.inv) (z (IsLocalRing.closedPoint ℂ))) :
    ∃ (Z : Scheme.{0}) (p : Z ⟶ T) (i : X ⟶ Z), IsAffine Z ∧ Flat p ∧
      LocallyOfFiniteType p ∧ IsPullback i q p (j₀) ∧
      ¬ ∃ t : T ⟶ Z, sp ρ ≫ t = z ≫ i ∧ t ≫ p = 𝟙 _ := by
  let B := Scheme.Γ.obj (Opposite.op X)
  let t := (Spec.preimage (X.isoSpec.inv ≫ q)).hom
  let _ : Algebra R B := t.toAlgebra
  let _ : Algebra A B := Algebra.compHom B (algebraMap A R)
  let _ : IsScalarTower A R B := IsScalarTower.of_algebraMap_eq' rfl
  have ht : Spec.algebraMap R B = X.isoSpec.inv ≫ q := Spec.map_preimage _
  have ht' : Flat (Spec.algebraMap R B) := by rw [ht]; infer_instance
  have ht'' : LocallyOfFiniteType (Spec.algebraMap R B) := by rw [ht]; infer_instance
  let _ : Module.Flat R B := RingHom.flat_algebraMap_iff.mp
    ((HasRingHomProperty.Spec_iff (P := @Flat)).mp ht')
  let _ : Algebra.FiniteType R B := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp ht'')
  have hs : Function.Surjective ρ := fun c => ⟨σ c, DFunLike.congr_fun hρ c⟩
  have hr := IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hs)
  have hz' : ρ e = 0 := RingHom.mem_ker.mp (hr.symm ▸ hm)
  let b : B →+* ℂ := (Spec.preimage (z ≫ X.isoSpec.hom)).hom
  have hb : sp b = z ≫ X.isoSpec.hom := Spec.map_preimage _
  have hb' : b.comp (algebraMap A B) = ρ := by
    apply PencilSlice.sp_inj
    change sp _ = sp _
    rw [IsScalarTower.algebraMap_eq A R B, ← RingHom.comp_assoc,sp_comp,sp_comp,hb,
      show sp (algebraMap R B) = _ from ht, Category.assoc,
      Category.assoc z,Category.assoc X.isoSpec.inv,Iso.hom_inv_id_assoc,← Category.assoc,hz]
    exact hu
  have h : LocalLifts e B := local_rings e q X.isoSpec ht
    (PencilSlice.local_affine_lifting σ ρ hρ e he hm hk q hn)
  have h' := affine_node (B := B) e ρ hs hz' u hu q z X.isoSpec ht b hb N
  obtain ⟨C,_,_,_,_,g,hg,hg',hn'⟩ :=
    affine (B := B) e he hm hk σ ρ hρ hr hI b (fun c => DFunLike.congr_fun hb' c) h h'
  have hg'' : g.toRingHom.comp (algebraMap A C) = (algebraMap R B).comp (Ideal.Quotient.mk J) :=
    RingHom.ext (fun a => (g.commutes a).trans (IsScalarTower.algebraMap_apply A R B a))
  refine ⟨_, Spec.algebraMap A C, X.isoSpec.hom ≫ sp g.toRingHom, inferInstance,
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance),
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance),?_,?_⟩
  · apply (quotient_pullback _ _ _ _ hg'' hg hg').of_iso X.isoSpec.symm
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
    · simp
    · simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom]
      exact ht
    · simp
    · simp
  rw [← Category.assoc,← hb]
  exact no_section ρ b g hn'

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing
