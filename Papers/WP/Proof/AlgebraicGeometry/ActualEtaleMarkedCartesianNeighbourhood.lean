import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! A lift through an actual étale marked chart becomes Cartesian after an open restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The section of an actual étale map is an open immersion, as a pullback
of the actual unramified diagonal. -/
theorem actualEtaleSection_isOpenImmersion {X B : Scheme.{0}} (f : X ⟶ B) [Etale f]
    (s : B ⟶ X) (hs : s ≫ f = 𝟙 B) : IsOpenImmersion s := by
  let j : X ⟶ pullback f f := pullback.lift (𝟙 X) (f ≫ s) (by rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
  let d := pullback.diagonal f
  have hComm : s ≫ j = s ≫ d := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc, pullback.diagonal_fst,
        Category.comp_id]
    · rw [Category.assoc, pullback.lift_snd, ← Category.assoc, hs, Category.id_comp,
        Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have H : IsPullback s s j d := by
    refine IsPullback.of_isLimit' ⟨hComm⟩ (PullbackCone.IsLimit.mk _ (fun c => c.fst ≫ f) ?_ ?_ ?_)
    · intro c
      have h := congrArg (· ≫ pullback.snd f f) c.condition
      rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id] at h
      have h₁ := congrArg (· ≫ pullback.fst f f) c.condition
      rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.diagonal_fst,
        Category.comp_id, Category.comp_id] at h₁
      rw [Category.assoc, h, ← h₁]
    · intro c
      have h := congrArg (· ≫ pullback.snd f f) c.condition
      rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.diagonal_snd, Category.comp_id] at h
      exact (Category.assoc _ _ _).trans h
    · intro c z hz _
      rw [← hz, Category.assoc, hs, Category.comp_id]
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion) H.flip inferInstance

/-- The literal section lift in an étale chart has an open neighbourhood
where the marked square of actual schemes is genuinely Cartesian. -/
theorem actualEtaleMarkedSquare_openCartesian {B X Y : Scheme.{0}} (f : Y ⟶ X) [Etale f]
    (s : B ⟶ Y) (t : B ⟶ X) [IsClosedImmersion t] (h : s ≫ f = t) :
    ∃ (U : Y.Opens) (u : B ⟶ U.toScheme), u ≫ U.ι = s ∧
      IsPullback u (𝟙 B) (U.ι ≫ f) t := by
  let P := pullback f t
  let j := pullback.fst f t
  let p := pullback.snd f t
  let l : B ⟶ P := pullback.lift s (𝟙 B) (h.trans (Category.id_comp _).symm)
  have hl : l ≫ j = s := pullback.lift_fst _ _ _
  have hp : l ≫ p = 𝟙 B := pullback.lift_snd _ _ _
  let : IsOpenImmersion l := actualEtaleSection_isOpenImmersion p l hp
  let D : Set P := (Set.range l)ᶜ
  have hD : IsClosed D := l.isOpenEmbedding.isOpen_range.isClosed_compl
  have hJ : IsClosed (j '' D) := j.isClosedEmbedding.isClosedMap _ hD
  let U : Y.Opens := ⟨(j '' D)ᶜ, hJ.isOpen_compl⟩
  have hRange : Set.range s ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    have hx : j (l x) = s x := congrArg (fun a : B ⟶ Y => a x) hl
    refine ⟨⟨s x, ?_⟩, rfl⟩
    show s x ∉ j '' D
    rintro ⟨z, hz, hzx⟩
    have he := j.isClosedEmbedding.injective (hzx.trans hx.symm)
    exact hz ⟨x, he.symm⟩
  let u := IsOpenImmersion.lift U.ι s hRange
  have hu : u ≫ U.ι = s := IsOpenImmersion.lift_fac _ _ _
  have hCart : IsPullback u l U.ι j := by
    apply IsOpenImmersion.isPullback u l U.ι j (hl.trans hu.symm)
    rw [Scheme.Opens.opensRange_ι]
    ext z
    change j z ∉ j '' D ↔ z ∈ Set.range l
    constructor
    · intro hz
      by_contra hNot
      exact hz ⟨z, hNot, rfl⟩
    · rintro ⟨x, rfl⟩ ⟨z, hz, he⟩
      exact hz ⟨x, (j.isClosedEmbedding.injective he).symm⟩
  refine ⟨U, u, hu, ?_⟩
  have H := (hCart.flip.paste_horiz (IsPullback.of_hasPullback f t).flip).flip
  rwa [show l ≫ pullback.snd f t = 𝟙 B from hp] at H

end WP.AlgebraicGeometry.MarkedCurves
