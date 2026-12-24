import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneUnramifiedBase
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneUnramifiedField
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! The relative unramified locus can be tested after restriction to
a single geometric fibre without a flatness assumption. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {X Y Z : Scheme.{0}} {ι : Type}

namespace Openness

open scoped TensorProduct

def locus (f : X ⟶ Y) : Set X :=
  {x | ∃ (T : Scheme.{0}) (i : T ⟶ X),
    IsOpenImmersion i ∧ x ∈ Set.range i ∧ FormallyUnramified (i ≫ f)}

theorem isOpen_locus (f : X ⟶ Y) : IsOpen (locus f) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨T,i,hi,hx,hf⟩
  exact ⟨Set.range i, fun _ hy => ⟨T,i,hi,hy,hf⟩, i.isOpenEmbedding.isOpenMap.isOpen_range,hx⟩

theorem comp (i : X ⟶ Y) (f : Y ⟶ Z) [IsOpenImmersion i] [FormallyUnramified f] :
    FormallyUnramified (i ≫ f) :=
  MorphismProperty.comp_mem _ _ _ (IsZariskiLocalAtSource.of_isOpenImmersion _) ‹_›

theorem affine {R S A : CommRingCat.{0}} (f : Spec A ⟶ Spec R) (z : Spec S ⟶ Spec R)
    [LocallyOfFiniteType f] [FormallyUnramified (pullback.snd f z)] (x : Spec A)
    (hx : f x ∈ Set.range z) : x ∈ locus f := by
  obtain ⟨y,hy⟩ := hx
  obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := z) x y hy.symm
  let φ := Spec.preimage f
  let ρ := Spec.preimage z
  let _ : Algebra R A := φ.hom.toAlgebra
  let _ : Algebra R S := ρ.hom.toAlgebra
  have hf : Spec.map φ = f := Spec.map_preimage _
  have hz : Spec.map ρ = z := Spec.map_preimage _
  have hft : φ.hom.FiniteType := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp
    (hf ▸ inferInstanceAs (LocallyOfFiniteType f))
  let _ : Algebra.FiniteType R A := hft
  let B := S ⊗[R] A
  let _ : Algebra A B := (Algebra.TensorProduct.includeRight : A →ₐ[R] B).toRingHom.toAlgebra
  let α := Spec.algebraMap A B
  let β := Spec.algebraMap S B
  have h : IsPullback α β f z := by
    rw [← hf, ← hz]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct R S A)).flip
  have hb : FormallyUnramified β := by
    rw [← h.isoPullback_hom_snd]
    exact comp _ _
  have hb' : (algebraMap S B).FormallyUnramified :=
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)
      (φ := CommRingCat.ofHom (algebraMap S B))).mp hb
  let _ : Algebra.FormallyUnramified S B := RingHom.formallyUnramified_algebraMap.mp hb'
  have hx : α (h.isoPullback.inv w) = x := by
    rw [← Scheme.Hom.comp_apply, h.isoPullback_inv_fst]
    exact hw
  have hu : x ∈ Algebra.unramifiedLocus R A := by
    rw [← hx]
    exact unramified (R := R) (S := S) (B := B) (h.isoPullback.inv w)
  let _ : Algebra.IsUnramifiedAt R x.asIdeal := hu
  obtain ⟨a,ha,hu⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := R) x.asIdeal
  let D := Localization.Away a
  let i := Spec.algebraMap A D
  have hi : IsOpenImmersion i := IsOpenImmersion.of_isLocalization a
  refine ⟨_,i,hi,?_,?_⟩
  · change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A D))
    rw [PrimeSpectrum.localization_away_comap_range D a]
    exact ha
  · have he : i ≫ f = Spec.algebraMap R D := by
      rw [← hf]
      unfold i Spec.algebraMap
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext (IsScalarTower.algebraMap_eq R A D).symm)
    rw [he]
    exact (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mpr
      (RingHom.formallyUnramified_algebraMap.mpr hu)

theorem over {R S : CommRingCat.{0}} (f : X ⟶ Spec R) (z : Spec S ⟶ Spec R)
    [LocallyOfFiniteType f] [FormallyUnramified (pullback.snd f z)] (x : X)
    (hx : f x ∈ Set.range z) : x ∈ locus f := by
  obtain ⟨i,y,rfl⟩ := X.affineCover.exists_eq x
  let j := X.affineCover.f i
  let _ : FormallyUnramified (pullback.snd (j ≫ f) z) := by
    let _ : IsOpenImmersion (pullback.snd j (pullback.fst f z)) :=
      MorphismProperty.pullback_snd j (pullback.fst f z) inferInstance
    rw [← pullbackRightPullbackFstIso_inv_snd_snd]
    let _ := comp (pullback.snd j (pullback.fst f z)) (pullback.snd f z)
    exact comp _ _
  obtain ⟨T,k,hk,⟨u,hu⟩,ht⟩ := affine (j ≫ f) z y hx
  exact ⟨T,k ≫ j,inferInstance,⟨u,congrArg j hu⟩,by rw [Category.assoc]; exact ht⟩

theorem under {W : Scheme.{0}} {f : X ⟶ Y} {z : Z ⟶ Y} {i : W ⟶ X} {q : W ⟶ Z}
    (h : IsPullback i q f z) (hc : ∀ x, f x ∈ Set.range z → x ∈ locus f) :
    FormallyUnramified q := by
  apply cover
  intro w
  obtain ⟨T,j,hj,⟨x,hx⟩,hu⟩ := hc (i w) ⟨q w,by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, h.w]⟩
  obtain ⟨v,_,hv⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := i) x w hx
  refine ⟨_,pullback.snd j i,inferInstance,⟨v,hv⟩,?_⟩
  exact MorphismProperty.of_isPullback (P := @FormallyUnramified)
    ((IsPullback.of_hasPullback j i).paste_vert h) hu

end Openness

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
