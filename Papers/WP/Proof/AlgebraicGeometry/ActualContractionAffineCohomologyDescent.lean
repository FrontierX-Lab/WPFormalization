import Papers.WP.Proof.AlgebraicGeometry.ActualContractionAcyclicCharts
import Papers.WP.Proof.AlgebraicGeometry.ActualNativeStructureH1AffineFlatChange
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! The actual contraction's sections descend along faithfully flat affine charts,
and its native structure cohomology vanishes by flat base change. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

private def sectionSpecEquiv (X : Scheme.{0}) (R : CommRingCat.{0}) :
    (R ⟶ Γ(X, ⊤)) ≃ (X ⟶ Spec R) where
  toFun u := ΓSpec.adjunction.homEquiv X (op R) u.op
  invFun u := ((ΓSpec.adjunction.homEquiv X (op R)).symm u).unop
  left_inv u := congrArg Quiver.Hom.unop ((ΓSpec.adjunction.homEquiv X (op R)).symm_apply_apply u.op)
  right_inv u := (ΓSpec.adjunction.homEquiv X (op R)).apply_symm_apply u

private theorem sectionSpecEquiv_comp {E X : Scheme.{0}} (c : E ⟶ X) {R : CommRingCat.{0}}
    (u : R ⟶ Γ(X, ⊤)) : sectionSpecEquiv E R (u ≫ c.appTop) = c ≫ sectionSpecEquiv X R u := by
  exact ΓSpec.adjunction.homEquiv_naturality_left c u.op

private theorem appTop_isIso_iff_spec_precomp_bijective {E X : Scheme.{0}} (c : E ⟶ X) :
    IsIso c.appTop ↔ ∀ (R : CommRingCat.{0}), Function.Bijective (fun (u : X ⟶ Spec R) => c ≫ u) := by
  rw [isIso_iff_yoneda_map_bijective]
  constructor
  · intro h R
    constructor
    · intro u v huv
      apply (sectionSpecEquiv X R).symm.injective
      apply (h R).1
      apply (sectionSpecEquiv E R).injective
      simpa only [sectionSpecEquiv_comp, Equiv.apply_symm_apply] using huv
    · intro v
      obtain ⟨u, hu⟩ := (h R).2 ((sectionSpecEquiv E R).symm v)
      refine ⟨sectionSpecEquiv X R u, ?_⟩
      change c ≫ sectionSpecEquiv X R u = v
      change u ≫ c.appTop = _ at hu
      rw [← sectionSpecEquiv_comp, hu, Equiv.apply_symm_apply]
  · intro h R
    constructor
    · intro u v huv
      apply (sectionSpecEquiv X R).injective
      apply (h R).1
      change c ≫ sectionSpecEquiv X R u = c ≫ sectionSpecEquiv X R v
      change u ≫ c.appTop = v ≫ c.appTop at huv
      rw [← sectionSpecEquiv_comp, ← sectionSpecEquiv_comp, huv]
    · intro v
      obtain ⟨u, hu⟩ := (h R).2 (sectionSpecEquiv E R v)
      refine ⟨(sectionSpecEquiv X R).symm u, (sectionSpecEquiv E R).injective ?_⟩
      change c ≫ u = _ at hu
      rw [sectionSpecEquiv_comp, Equiv.apply_symm_apply, hu]

/-- Affine faithfully flat descent for the regular functions of the actual
contraction. Its overlap is tested by the same acyclic chart. -/
theorem actualContraction_appTop_isIso_of_affineFaithfullyFlatChart
    {E X A : Scheme.{0}} [IsAffine X] [IsAffine A]
    (c : E ⟶ X) (a : A ⟶ X) [Flat a] [Surjective a] (H : ActualContractionAcyclicChart c a) :
    IsIso c.appTop := by
  let j := pullback.fst c a
  let k := pullback.snd c a
  let m := pullback.fst a a
  let n := pullback.snd a a
  let j₂ := pullback.fst c (m ≫ a)
  let k₂ := pullback.snd c (m ≫ a)
  let : IsAffineHom a := inferInstance
  let : IsAffine (pullback a a) := inferInstance
  let : Flat m := inferInstance
  let : EffectiveEpi a := inferInstance
  let : EffectiveEpi j := inferInstance
  have hOne : IsIso k.appTop :=
    Eq.mp (congrArg (fun b : A ⟶ X => IsIso (pullback.snd c b).appTop) (Category.id_comp a)) (H (𝟙 A)).1
  have hTwo : IsIso k₂.appTop := (H m).1
  apply (appTop_isIso_iff_spec_precomp_bijective c).mpr
  intro R
  have h₁ := (appTop_isIso_iff_spec_precomp_bijective k).mp hOne R
  have h₂ := (appTop_isIso_iff_spec_precomp_bijective k₂).mp hTwo R
  have hCart : j ≫ c = k ≫ a := pullback.condition
  constructor
  · intro u v huv
    change c ≫ u = c ≫ v at huv
    apply (cancel_epi a).mp
    apply h₁.1
    change k ≫ a ≫ u = k ≫ a ≫ v
    rw [← Category.assoc, ← Category.assoc, ← hCart, Category.assoc, Category.assoc, huv]
  · intro u
    obtain ⟨v, hv⟩ := h₁.2 (j ≫ u)
    change k ≫ v = j ≫ u at hv
    have hComp : m ≫ v = n ≫ v := by
      have hl : j₂ ≫ c = (k₂ ≫ m) ≫ a := (pullback.condition (f := c) (g := m ≫ a)).trans (Category.assoc _ _ _).symm
      have hr : j₂ ≫ c = (k₂ ≫ n) ≫ a := hl.trans (by
        simp only [Category.assoc]
        exact congrArg (k₂ ≫ ·) (pullback.condition (f := a) (g := a)))
      let left := pullback.lift j₂ (k₂ ≫ m) hl
      let right := pullback.lift j₂ (k₂ ≫ n) hr
      apply h₂.1
      change k₂ ≫ m ≫ v = k₂ ≫ n ≫ v
      calc
        k₂ ≫ m ≫ v = left ≫ k ≫ v := by rw [← Category.assoc left k, pullback.lift_snd, Category.assoc]
        _ = j₂ ≫ u := by rw [hv, ← Category.assoc, pullback.lift_fst]
        _ = right ≫ k ≫ v := by rw [hv, ← Category.assoc, pullback.lift_fst]
        _ = k₂ ≫ n ≫ v := by rw [← Category.assoc right k, pullback.lift_snd, Category.assoc]
    have hCompat {S : Scheme.{0}} (s t : S ⟶ A) (h : s ≫ a = t ≫ a) : s ≫ v = t ≫ v := by
      let b := pullback.lift s t h
      have hb := congrArg (b ≫ ·) hComp
      rw [← Category.assoc, ← Category.assoc, pullback.lift_fst, pullback.lift_snd] at hb
      exact hb
    refine ⟨EffectiveEpi.desc a v hCompat, (cancel_epi j).mp ?_⟩
    rw [← Category.assoc, hCart, Category.assoc, EffectiveEpi.fac, hv]

/-- The actual contraction over a faithfully flat affine chart has zero
native structure H¹, by flat scalar change of its original coefficient ring. -/
theorem actualContraction_structureH1_subsingleton_of_faithfullyFlatChart
    {E X A : Scheme.{0}} [IsAffine X] [IsAffine A]
    (c : E ⟶ X) (a : A ⟶ X) [Flat a] [Surjective a] [CompactSpace E]
    [IsAffineHom (pullback.diagonal (terminal.from E))] (H : ActualContractionAcyclicChart c a) :
    letI := structureHasExt E; Subsingleton ((structureAb E).H 1) := by
  let R := Γ(X, ⊤)
  let S := Γ(A, ⊤)
  let : Algebra R S := a.appTop.hom.toAlgebra
  let : Module.FaithfullyFlat R S := (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine a).mp
    ⟨inferInstance, inferInstance⟩
  let r := X.isoSpec.hom
  let s := A.isoSpec.hom
  let v := Spec.map (CommRingCat.ofHom (algebraMap R S))
  have hCart : IsPullback a s r v := IsPullback.of_vert_isIso (CommSq.mk
    (ΓSpec.adjunction.unit_naturality a).symm)
  have h : letI := structureHasExt (pullback c a); Subsingleton ((structureAb (pullback c a)).H 1) :=
    Eq.mp (congrArg (fun b : A ⟶ X => letI := structureHasExt (pullback c b);
      Subsingleton ((structureAb (pullback c b)).H 1)) (Category.id_comp a)) (H (𝟙 A)).2
  let e := nativeStructureH1_affineFlatChange ((IsPullback.of_hasPullback c a).paste_vert hCart)
  have ht : Subsingleton (S ⊗[R] nativeAffineStructureCohomology (c ≫ r) 1) := e.toEquiv.subsingleton_congr.mpr h
  have hN : Subsingleton (nativeAffineStructureCohomology (c ≫ r) 1) :=
    (Module.FaithfullyFlat.subsingleton_tensorProduct_iff_right (R := R) (M := S)
      (N := nativeAffineStructureCohomology (c ≫ r) 1)).mp ht
  exact hN

end WP.AlgebraicGeometry.MarkedCurves
