import Papers.WP.Proof.AlgebraicGeometry.AffineSmoothAtLocalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualSmoothClosedFibreLocalMark

/-! Relative smoothness of the actual affine original from its closed field fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Prestable

namespace WP.AlgebraicGeometry

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

private abbrev f := Spec.map (CommRingCat.ofHom (algebraMap R A))

/-- The actual smooth locus of an affine map computes to smoothness of its local algebra. -/
theorem actualSpec_mem_smoothLocus_iff [Algebra.FinitePresentation R A] (x : Spec (CommRingCat.of A)) :
    letI : LocallyOfFinitePresentation (f (R := R) (A := A)) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
        (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    x ∈ (f (R := R) (A := A)).smoothLocus ↔ Algebra.IsSmoothAt R x.asIdeal := by
  let : LocallyOfFinitePresentation (f (R := R) (A := A)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
      (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let xR := (f (R := R) (A := A)) x
  let : x.asIdeal.LiesOver xR.asIdeal := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver xR.asIdeal x.asIdeal
  rw [Scheme.Hom.mem_smoothLocus]
  change ((Spec.map (CommRingCat.ofHom (algebraMap R A))).stalkMap x).hom.FormallySmooth ↔ _
  have he := RingHom.FormallySmooth.respectsIso.arrow_mk_iso_iff
    (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap R A)) x)
  refine he.trans ?_
  change (algebraMap (Localization.AtPrime xR.asIdeal) (Localization.AtPrime x.asIdeal)).FormallySmooth ↔ _
  rw [RingHom.formallySmooth_algebraMap]
  exact Algebra.FormallySmooth.iff_restrictScalars.symm

/-- Smoothness on an actual field fibre gives smoothness of the corresponding
point of the original flat affine morphism. -/
theorem actualSpec_mem_smoothLocus_of_closedFibre [Module.Flat R A] [Algebra.FinitePresentation R A]
    (m : Ideal R) [m.IsMaximal] :
    let K := R ⧸ m
    letI : Field K := Ideal.Quotient.field m
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m))
    letI : LocallyOfFinitePresentation (f (R := R) (A := A)) :=
      (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
        (RingHom.finitePresentation_algebraMap.mpr inferInstance)
    ∀ (x : ↥(pullback i (f (R := R) (A := A)))), SmoothAt (pullback.fst i (f (R := R) (A := A))) x →
      pullback.snd i (f (R := R) (A := A)) x ∈ (f (R := R) (A := A)).smoothLocus := by
  intro K i x hx
  let : Field K := Ideal.Quotient.field m
  let : LocallyOfFinitePresentation (f (R := R) (A := A)) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
        (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  let g : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of R) := f
  let κ := m.ResidueField
  let eK : K ≃ₐ[K] κ := AlgEquiv.ofBijective (Algebra.ofId K κ) m.bijective_algebraMap_quotient_residueField
  let j := (Scheme.Spec.mapIso eK.toRingEquiv.toCommRingCatIso.op).hom
  let iκ := Spec.map (CommRingCat.ofHom (algebraMap R κ))
  have hI : j ≫ i = iκ := by
    change Spec.map (CommRingCat.ofHom (algebraMap K κ)) ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk m)) = _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R K κ).symm)
  let h := pullback.map iκ g i g j (𝟙 _) (𝟙 _) (by simpa only [Category.comp_id] using hI.symm) (by rw [Category.id_comp, Category.comp_id])
  let e := (pullbackSpecIso R κ A).symm ≪≫ asIso h
  let d := Spec.map (CommRingCat.ofHom (algebraMap κ (m.Fiber A)))
  let t := e.inv x
  have he₀ : e.hom ≫ pullback.fst i g = d ≫ j := by
    change ((pullbackSpecIso R κ A).inv ≫ h) ≫ pullback.fst i g = _
    rw [Category.assoc, show h ≫ pullback.fst i g = pullback.fst iκ g ≫ j from
      pullback.lift_fst _ _ _, ← Category.assoc, pullbackSpecIso_inv_fst']
  have he₁ : e.hom ≫ pullback.snd i g =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] m.Fiber A).toRingHom) := by
    change ((pullbackSpecIso R κ A).inv ≫ h) ≫ pullback.snd i g = _
    rw [Category.assoc, show h ≫ pullback.snd i g = pullback.snd iκ g ≫ 𝟙 _ from
      pullback.lift_snd _ _ _, Category.comp_id, pullbackSpecIso_inv_snd]
    rfl
  let : LocallyOfFinitePresentation d := (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mpr
        (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have hOld : x ∈ (pullback.fst i g).smoothLocus := by
    obtain ⟨Z, k, hk, z, hz, hSmooth⟩ := hx
    let : IsOpenImmersion k := hk
    let : SmoothOfRelativeDimension 1 (k ≫ pullback.fst i g) := hSmooth
    let : Smooth (k ≫ pullback.fst i g) := SmoothOfRelativeDimension.smooth 1 _
    have hx' : z ∈ k ⁻¹ᵁ (pullback.fst i g).smoothLocus := by
      rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
      trivial
    exact hz ▸ hx'
  have hLift : t ∈ (d ≫ j).smoothLocus := by
    have ht' : t ∈ e.hom ⁻¹ᵁ (pullback.fst i g).smoothLocus := by
      rw [Scheme.Hom.mem_preimage]
      change (e.inv ≫ e.hom) x ∈ _
      rw [Iso.inv_hom_id]
      exact hOld
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.mem_smoothLocus, he₀] at ht'
    exact ht'
  have hLocal : t ∈ d.smoothLocus := by
    rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp] at hLift
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso (j.stalkMap (d t)) _).mp hLift
  have hAlg := (actualSpec_mem_smoothLocus_iff (R := κ) (A := m.Fiber A) t).mp hLocal
  have hSmooth := algebra_isSmoothAt_of_smoothAt_localFibre m t.asIdeal hAlg
  have ht : pullback.snd i g x =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight : A →ₐ[R] m.Fiber A).toRingHom) t := by
    rw [← he₁, ← Scheme.Hom.comp_apply]
    change pullback.snd i g x = pullback.snd i g ((e.inv ≫ e.hom) x)
    rw [Iso.inv_hom_id]
    rfl
  rw [ht]
  exact (actualSpec_mem_smoothLocus_iff _).mpr hSmooth

end WP.AlgebraicGeometry
