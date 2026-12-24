import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! Chartwise surjections give a projective closed immersion once the
actual image is closed and is covered by the chosen target charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomogeneousLocalization TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem closedImmersion_of_imageOpenCover {X Y : Scheme.{0}} (f : X ⟶ Y)
    (hClosed : IsClosed (Set.range f)) {ι : Type}
    (U : ι → Scheme.{0}) (j : ∀ i, U i ⟶ Y) [∀ i, IsOpenImmersion (j i)]
    (hCover : ∀ x : X, ∃ i, f x ∈ Set.range (j i))
    (hClosedChart : ∀ i, IsClosedImmersion (pullback.snd f (j i))) : IsClosedImmersion f := by
  let V : Y.Opens := ⟨(Set.range f)ᶜ, hClosed.isOpen_compl⟩
  let C : Y.OpenCover := Scheme.Cover.mkOfCovers (ι ⊕ Unit)
    (Sum.elim U (fun _ => V.toScheme)) (fun i => by
      cases i with
      | inl k => exact j k
      | inr _ => exact V.ι)
    (fun y => by
      by_cases hy : y ∈ Set.range f
      · obtain ⟨x, rfl⟩ := hy
        obtain ⟨i, hi⟩ := hCover x
        exact ⟨.inl i, hi⟩
      · exact ⟨.inr (), ⟨⟨y, hy⟩, rfl⟩⟩)
    (fun i => by cases i <;> infer_instance)
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) C).mpr
  intro i
  cases i with
  | inl k => exact hClosedChart k
  | inr _ =>
    change IsClosedImmersion (pullback.snd f V.ι)
    let : IsEmpty ↥(pullback f V.ι) := ⟨fun z => by
      have h := congrArg (fun t : pullback f V.ι ⟶ Y => t z)
        (pullback.condition (f := f) (g := V.ι))
      change f (pullback.fst f V.ι z) = (pullback.snd f V.ι z).val at h
      exact (pullback.snd f V.ι z).property ⟨pullback.fst f V.ι z, h⟩⟩
    infer_instance

variable {A B σ τ : Type} [CommRing A] [CommRing B]
  [SetLike σ A] [SetLike τ B] [AddSubgroupClass σ A] [AddSubgroupClass τ B]
  {G : ℕ → σ} {H : ℕ → τ} [GradedRing G] [GradedRing H] (f : G →+*ᵍ H)

set_option maxHeartbeats 1700000 in
-- Pull back the original target charts and use the complement of the image.
/-- Surjectivity of the original homogeneous chart rings gives a closed
immersion of the glued projective morphism when its actual image is closed. -/
theorem actualProj_gradedMapOfCover_isClosedImmersion {g : Proj H ⟶ Proj G}
    (hClosed : IsClosed (Set.range g)) {ι : Type} (d : ι → ℕ) (s : ι → A)
    (hs : ∀ i, s i ∈ G (d i)) (hd : ∀ i, 0 < d i)
    (hCover : ∀ x : Proj H, ∃ i, x ∈ Proj.basicOpen H (f (s i)))
    (hf : ∀ i, Function.Surjective (Away.map f (s i)))
    (hPatch : ∀ i, Proj.awayι H (f (s i)) (f.map_mem (hs i)) (hd i) ≫ g =
      Spec.map (CommRingCat.ofHom (Away.map f (s i))) ≫ Proj.awayι G (s i) (hs i) (hd i))
    (hPreimage : ∀ i, g ⁻¹ᵁ Proj.basicOpen G (s i) = Proj.basicOpen H (f (s i))) :
    IsClosedImmersion g := by
  let U (i : ι) := Spec (CommRingCat.of (Away G (s i)))
  let j (i : ι) : U i ⟶ Proj G := Proj.awayι G (s i) (hs i) (hd i)
  let k (i : ι) := Proj.awayι H (f (s i)) (f.map_mem (hs i)) (hd i)
  let p (i : ι) := Spec.map (CommRingCat.ofHom (Away.map f (s i)))
  have hImages (x : Proj H) : ∃ i, g x ∈ Set.range (j i) := by
    obtain ⟨i, hi⟩ := hCover x
    have hxi : g x ∈ Proj.basicOpen G (s i) := by
      change x ∈ g ⁻¹ᵁ Proj.basicOpen G (s i)
      rwa [hPreimage i]
    refine ⟨i, ?_⟩
    change g x ∈ (j i).opensRange
    rwa [Proj.opensRange_awayι]
  apply closedImmersion_of_imageOpenCover g hClosed U j hImages
  intro i
  have Hpb : IsPullback (p i) (k i) (j i) g := by
    apply IsOpenImmersion.isPullback
    · exact hPatch i
    · change g ⁻¹ᵁ (j i).opensRange = (k i).opensRange
      rw [Proj.opensRange_awayι, Proj.opensRange_awayι]
      exact hPreimage i
  rw [← Hpb.flip.isoPullback_inv_snd,
    MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion]
  exact IsClosedImmersion.spec_of_surjective _ (hf i)

end WP.AlgebraicGeometry.MarkedCurves
