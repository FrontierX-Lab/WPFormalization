import Papers.WP.Proof.AlgebraicGeometry.ActualFaithfullyFlatConductorRingDescent
import Mathlib.RingTheory.TensorProduct.Pi

/-! A finite jointly surjective family of actual flat affine charts
reflects the exact four-map conductor ring pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {ι : Type}

private abbrev familyMap {A B : ι → Type} [∀ i, CommRing (A i)] [∀ i, CommRing (B i)]
    (f : ∀ i, A i →+* B i) : (∀ i, A i) →+* (∀ i, B i) :=
  RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom A i)

private theorem familyIsPullback {W X Y Z : ι → Type}
    [∀ i, CommRing (W i)] [∀ i, CommRing (X i)] [∀ i, CommRing (Y i)] [∀ i, CommRing (Z i)]
    (a : ∀ i, W i →+* X i) (b : ∀ i, W i →+* Y i)
    (f : ∀ i, X i →+* Z i) (g : ∀ i, Y i →+* Z i)
    (h : ∀ i, IsPullback (CommRingCat.ofHom (a i)) (CommRingCat.ofHom (b i))
      (CommRingCat.ofHom (f i)) (CommRingCat.ofHom (g i))) :
    IsPullback (CommRingCat.ofHom (familyMap a)) (CommRingCat.ofHom (familyMap b))
      (CommRingCat.ofHom (familyMap f)) (CommRingCat.ofHom (familyMap g)) := by
  have hc : CommRingCat.ofHom (familyMap a) ≫ CommRingCat.ofHom (familyMap f) =
      CommRingCat.ofHom (familyMap b) ≫ CommRingCat.ofHom (familyMap g) := by
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (h i).w (x i)
  refine ⟨⟨hc⟩, ⟨PullbackCone.isLimitAux' _ fun Q ↦ ?_⟩⟩
  let L (i : ι) := Q.fst ≫ CommRingCat.ofHom (Pi.evalRingHom X i)
  let R (i : ι) := Q.snd ≫ CommRingCat.ofHom (Pi.evalRingHom Y i)
  have hw (i : ι) : L i ≫ CommRingCat.ofHom (f i) = R i ≫ CommRingCat.ofHom (g i) := by
    apply ConcreteCategory.hom_ext
    intro x
    exact congrFun (ConcreteCategory.congr_hom Q.condition x) i
  let d := CommRingCat.ofHom (RingHom.pi (fun i ↦ ((h i).lift (L i) (R i) (hw i)).hom))
  refine ⟨d, ?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom ((h i).lift_fst (L i) (R i) (hw i)) x
  · apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom ((h i).lift_snd (L i) (R i) (hw i)) x
  · intro m hm hn
    have he (i : ι) : m ≫ CommRingCat.ofHom (Pi.evalRingHom W i) =
        (h i).lift (L i) (R i) (hw i) := by
      apply (h i).hom_ext
      · apply ConcreteCategory.hom_ext
        intro x
        exact (congrFun (ConcreteCategory.congr_hom hm x) i).trans
          (ConcreteCategory.congr_hom ((h i).lift_fst (L i) (R i) (hw i)) x).symm
      · apply ConcreteCategory.hom_ext
        intro x
        exact (congrFun (ConcreteCategory.congr_hom hn x) i).trans
          (ConcreteCategory.congr_hom ((h i).lift_snd (L i) (R i) (hw i)) x).symm
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    exact ConcreteCategory.congr_hom (he i) x

variable (A : Type) [CommRing A] (T : ι → Type) [∀ i, CommRing (T i)] [∀ i, Algebra A (T i)]

private def tensorFamilyIso [Fintype ι] [DecidableEq ι] (B : Type) [CommRing B] [Algebra A B] :
    CommRingCat.of ((∀ i, T i) ⊗[A] B) ≅ CommRingCat.of (∀ i, T i ⊗[A] B) :=
  ((Algebra.TensorProduct.comm A (∀ i, T i) B).trans
    ((Algebra.TensorProduct.piRight A A B T).trans
      (AlgEquiv.piCongrRight fun i ↦
        Algebra.TensorProduct.comm A B (T i)))).toRingEquiv.toCommRingCatIso

private abbrev baseRingMap (Q M N : Type) [CommRing Q] [CommRing M] [CommRing N]
    [Algebra A Q] [Algebra A M] [Algebra A N] (m : M →ₐ[A] N) :=
  (Algebra.TensorProduct.map (AlgHom.id A Q) m).toRingHom

private theorem tensorFamilyIso_natural [Fintype ι] [DecidableEq ι] {B C : Type}
    [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (m : B →ₐ[A] C) :
    (tensorFamilyIso A T B).hom ≫
      CommRingCat.ofHom (familyMap (fun i ↦ baseRingMap A (T i) B C m)) =
      CommRingCat.ofHom (baseRingMap A (∀ i, T i) B C m) ≫ (tensorFamilyIso A T C).hom := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r s => rfl
  | add x y hx hy => exact (map_add _ _ _).trans (by rw [hx, hy, map_add])

private theorem piFaithfullyFlat [Finite ι] [∀ i, Module.Flat A (T i)]
    (h : ∀ p : PrimeSpectrum A, ∃ (i : ι) (x : PrimeSpectrum (T i)),
      x.comap (algebraMap A (T i)) = p) : Module.FaithfullyFlat A (∀ i, T i) := by
  let _ := Fintype.ofFinite ι
  let _ : Module.Flat A (∀ i, T i) := Module.Flat.of_linearEquiv
    (DirectSum.linearEquivFunOnFintype A ι T).symm
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  obtain ⟨i, x, hx⟩ := h p
  exact ⟨x.comap (Pi.evalRingHom T i), hx⟩

set_option maxHeartbeats 2100000 in
-- Compute the faithfully flat product chart as the exact product of all the original charts.
/-- Exact ring pullback may be checked on a finite jointly surjective
family of actual flat affine charts using the exact tensor-product
maps of the original affine conductor square. -/
theorem actualAffineConductorRingPullback_of_finiteFlatCover [Finite ι] [∀ i, Module.Flat A (T i)]
    {W X Y Z : Type} [CommRing W] [CommRing X] [CommRing Y] [CommRing Z]
    [Algebra A W] [Algebra A X] [Algebra A Y] [Algebra A Z]
    (a : W →ₐ[A] X) (b : W →ₐ[A] Y) (f : X →ₐ[A] Z) (g : Y →ₐ[A] Z)
    (w : f.comp a = g.comp b)
    (cover : ∀ p : PrimeSpectrum A, ∃ (i : ι) (x : PrimeSpectrum (T i)),
      x.comap (algebraMap A (T i)) = p)
    (h : ∀ i, IsPullback (CommRingCat.ofHom (baseRingMap A (T i) W X a))
      (CommRingCat.ofHom (baseRingMap A (T i) W Y b))
      (CommRingCat.ofHom (baseRingMap A (T i) X Z f))
      (CommRingCat.ofHom (baseRingMap A (T i) Y Z g))) :
    IsPullback (CommRingCat.ofHom a.toRingHom) (CommRingCat.ofHom b.toRingHom)
      (CommRingCat.ofHom f.toRingHom) (CommRingCat.ofHom g.toRingHom) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ : Module.FaithfullyFlat A (∀ i, T i) := piFaithfullyFlat A T cover
  apply actualAffineConductorRingPullback_of_faithfullyFlat A a b f g (∀ i, T i) w
  let H := familyIsPullback _ _ _ _ h
  exact H.of_iso' (tensorFamilyIso A T W) (tensorFamilyIso A T X)
    (tensorFamilyIso A T Y) (tensorFamilyIso A T Z)
    (tensorFamilyIso_natural A T a) (tensorFamilyIso_natural A T b)
    (tensorFamilyIso_natural A T f) (tensorFamilyIso_natural A T g)

end WP.AlgebraicGeometry.MarkedCurves
