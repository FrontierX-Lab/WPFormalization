import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopFieldCharts

/-! Base change of the unmodified open and its covering with the affine node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K : Type} [Field K] {X Y Z : Scheme.{0}} {g n : ℕ}
local notation "k" => Spec (CommRingCat.of K)
local notation "o" => IsLocalRing.closedPoint K
variable {B : Type} [CommRing B] [Algebra K B]
local notation:max "pt " A:max => Spec (CommRingCat.of A)
namespace Pinch

variable {q : X ⟶ pt K} {a b : pt K ⟶ X} (P : Pinch q a b)
open TensorProduct Scalar SepTree.Cutting

variable (L : Type) [Field L] [Algebra K L]
local notation "A" => L ⊗[K] P.ring
local notation "F" => baseChangedAugmentation (T := L) P.f
local notation "G" => baseChangedAugmentation (T := L) P.l
local notation "E" => AlgHom.equalizer (F) (G)
local notation "β" => Spec.algebraMap K L
local notation "α" => pullback.fst q (β)
local notation "γ" => pullback.fst P.d (β)
local notation "m'" => fibreMap (β) P.m P.over_base

abbrev unmodified : (pullback q (β)).Opens := (α) ⁻¹ᵁ P.V

abbrev into : (P.unmodified L).toScheme ⟶ pullback P.d (β) :=
  (P.unmodified L).ι ≫ (m')

theorem into_pb : IsPullback (P.into L) ((α) ∣_ P.V) (γ) P.w := by
  rw [← P.unchanged]
  exact (isPullback_morphismRestrict (α) P.V).flip.paste_horiz
    (fibreMap_pullback (β) P.m P.over_base)

theorem into_open : IsOpenImmersion (P.into L) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion) (P.into_pb L).flip inferInstance

theorem into_local : IsPullback (P.unmodified L).ι (𝟙 _) (m') (P.into L) := by
  refine IsPullback.of_right ?_ (Category.id_comp _).symm
    (fibreMap_pullback (β) P.m P.over_base).flip
  rw [(P.into_pb L).w]
  change IsPullback (((α) ⁻¹ᵁ P.V).ι ≫ (α)) (𝟙 _) P.m _
  rw [← (isPullback_morphismRestrict (α) P.V).w]
  have hi : IsPullback ((α) ∣_ P.V) (𝟙 _) (𝟙 _) ((α) ∣_ P.V) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id,Category.id_comp]⟩
  exact hi.paste_horiz P.local_id

theorem field_covers : Set.range (P.nodeChart L) ∪ Set.range (P.into L) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  rcases P.covers.symm.le (Set.mem_univ ((γ) y)) with ⟨x,hx⟩ | ⟨x,hx⟩
  · obtain ⟨u,hu,_⟩ := Scheme.exists_preimage_of_isPullback (P.nodeChart_pb L) y x hx.symm
    exact Or.inl ⟨u,hu⟩
  obtain ⟨u,hu,_⟩ := Scheme.exists_preimage_of_isPullback (P.into_pb L) y x hx.symm
  exact Or.inr ⟨u,hu⟩

theorem preimage_point {c : pt K ⟶ X} (hc : c ≫ q = 𝟙 _)
    {t : pt L ⟶ pullback q (β)} (ht : t ≫ (α) = (β) ≫ c)
    (ht' : t ≫ pullback.snd q (β) = 𝟙 _) (x : ↥(pullback q (β))) :
    (α) x = c o ↔ x = t (IsLocalRing.closedPoint L) := by
  have H : IsPullback t (β) (α) c := by
    refine IsPullback.of_right ?_ ht (IsPullback.of_hasPullback q (β)).flip
    rw [ht',hc]
    exact IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp,Category.comp_id]⟩
  constructor
  · intro hx
    obtain ⟨u,hu,_⟩ := Scheme.exists_preimage_of_isPullback H x o hx
    exact hu.symm.trans (congrArg t (Subsingleton.elim _ _))
  rintro rfl
  rw [← Scheme.Hom.comp_apply,ht,Scheme.Hom.comp_apply]
  exact congrArg c (Subsingleton.elim _ _)

end Pinch

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
