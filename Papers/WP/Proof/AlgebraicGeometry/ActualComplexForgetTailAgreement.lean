import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailUniqueSection

/-! Descending a comparison with prescribed restriction along a flat curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Tail

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

theorem closed_agreement {q : B ⟶ C} [IsSeparated q] (p : A ⟶ T) [UniversallyOpen p]
    (f g : A ⟶ B) (h : f ≫ q = g ≫ q) :
    ∃ Z : Set T, IsClosed Z ∧ ∀ {W : Scheme.{0}} (y : W ⟶ T), IsReduced (pullback p y) →
      (Set.range y ⊆ Z ↔ pullback.fst p y ≫ f = pullback.fst p y ≫ g) := by
  let P := Over.mk (f ≫ q)
  let Q := Over.mk q
  let a : P ⟶ Q := Over.homMk f rfl
  let b : P ⟶ Q := Over.homMk g h.symm
  let _ : IsSeparated Q.hom := inferInstanceAs (IsSeparated q)
  let i := (equalizer.ι a b).left
  let _ : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (equalizer.ι a b).left)
  have ei : i ≫ f = i ≫ g :=
    congrArg (fun l : equalizer a b ⟶ Q => l.left) (equalizer.condition a b)
  let Z : Set T := (p '' (Set.range i)ᶜ)ᶜ
  refine ⟨Z,(p.isOpenMap _ i.isClosedEmbedding.isClosed_range.isOpen_compl).isClosed_compl,?_⟩
  intro W y hr
  let u := pullback.fst p y
  have hu : Set.range u = p ⁻¹' Set.range y := Scheme.Pullback.range_fst _ _
  constructor
  · intro hy
    have hc : Set.range u ⊆ Set.range i := by
      intro t ht
      rw [hu] at ht
      by_contra hn
      exact hy ht ⟨t,hn,rfl⟩
    let l := pullback.fst u i
    have hl : Surjective l := by
      constructor
      apply Set.range_eq_univ.mp
      rw [Scheme.Pullback.range_fst]
      exact Set.eq_univ_of_forall fun z => hc (Set.mem_range_self z)
    let _ : IsIso l := isIso_of_isClosedImmersion_of_surjective l
    apply (cancel_epi l).mp
    have he : l ≫ u = pullback.snd u i ≫ i := pullback.condition
    change l ≫ u ≫ f = l ≫ u ≫ g
    rw [← Category.assoc,← Category.assoc,he,Category.assoc,Category.assoc,ei]
  intro he t ht
  rintro ⟨z,hz,rfl⟩
  let J : Over.mk (u ≫ P.hom) ⟶ P := Over.homMk u rfl
  have hj : J ≫ a = J ≫ b := Over.OverMorphism.ext he
  have hv : (equalizer.lift J hj).left ≫ i = u :=
    congrArg (fun l : Over.mk (u ≫ P.hom) ⟶ P => l.left) (equalizer.lift_ι J hj)
  obtain ⟨s,rfl⟩ := (show z ∈ Set.range u from hu ▸ ht)
  exact hz ⟨(equalizer.lift J hj).left s,congrArg (fun j : pullback p y ⟶ A => j s) hv⟩

theorem compare_over (p : T ⟶ S) [IsReduced S] [IsProper p] [FormallyUnramified p]
    (l : A ⟶ T) [UniversallyOpen l] [GeometricallyReduced l]
    {q : B ⟶ C} [IsSeparated q] (f g : A ⟶ B) (h : f ≫ q = g ≫ q)
    (e : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : pt K ⟶ S),
      ∃! y : pt K ⟶ T, y ≫ p = x ∧ pullback.fst l y ≫ f = pullback.fst l y ≫ g) :
    ∃ y : S ⟶ T, y ≫ p = 𝟙 _ ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (x : pt K ⟶ S),
      pullback.fst l (x ≫ y) ≫ f = pullback.fst l (x ≫ y) ≫ g := by
  obtain ⟨Z,hZ,hz⟩ := closed_agreement l f g h
  have E : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : pt K ⟶ S),
      ∃! y : pt K ⟶ T, y ≫ p = x ∧ Set.range y ⊆ Z := by
    intro K _ _ x
    simp_rw [fun y : pt K ⟶ T => hz y (GeometricallyReduced.geometrically_isReduced y _ _
      (.of_hasPullback _ _))]
    exact e K x
  obtain ⟨y,hy,ht⟩ := section_of_points p Z hZ E
  refine ⟨y,hy,?_⟩
  intro K _ _ x
  apply (hz _ (GeometricallyReduced.geometrically_isReduced _ _ _
    (.of_hasPullback _ _))).mp
  exact fun _ ⟨u,hu⟩ => ht ⟨x u,hu⟩

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
