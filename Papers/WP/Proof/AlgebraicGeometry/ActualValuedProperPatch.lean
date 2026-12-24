import Papers.WP.Proof.AlgebraicGeometry.ActualValuedMarkedAxisChart

/-! Separating marked sections over valuation rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial TopologicalSpace
open WP.Geometry WP.AlgebraicGeometry.UniversalSmoothing
open scoped WP.Geometry.RelativeP1 WP.AlgebraicGeometry.UniversalSmoothing.BaseChange
  WP.AlgebraicGeometry.UniversalSmoothing.ActualOverlaps

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree

variable {R : Type} [CommRing R] {S T U V W Y Z : Scheme.{0}}
local notation "B" => Spec (CommRingCat.of R)
local notation "A" => Spec (CommRingCat.of (Polynomial R))

def pairCover (i : U ⟶ S) (k : V ⟶ S) [IsOpenImmersion i] [IsOpenImmersion k]
    (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range k) : S.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => if b then V else U)
    (fun b => match b with | false => i | true => k)
    (fun x => (hc x).elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩))
    (by intro b; cases b <;> assumption)

theorem opens_of_cartesian {i : U ⟶ S} [IsOpenImmersion i] {f : V ⟶ S} {l : Y ⟶ U}
    {k : Y ⟶ V} [IsOpenImmersion k] (h : IsPullback l k i f) :
    f ⁻¹ᵁ i.opensRange = k.opensRange := by
  ext x
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨y, _, hy⟩ := Scheme.exists_preimage_of_isPullback h u x hu
    exact ⟨y, hy⟩
  rintro ⟨y, rfl⟩
  exact ⟨l y, congrArg (fun m => m y) h.w⟩

/-- Replacing one open by a proper modification which is unchanged
over the overlap with the other open. -/
structure Patch (i : U ⟶ S) (k : V ⟶ S) (f : Y ⟶ U) where
  src : Scheme.{0}
  down : src ⟶ S
  inside : Y ⟶ src
  outside : V ⟶ src
  inner : IsPullback f inside i down
  outer : IsPullback (𝟙 _) outside k down

namespace Patch

variable {i : U ⟶ S} {k : V ⟶ S} {f : Y ⟶ U}
    [IsOpenImmersion i] [IsOpenImmersion k]

theorem make (l : pullback i k ⟶ Y)
    (h : IsPullback (𝟙 _) l (pullback.fst i k) f) : Nonempty (Patch i k f) := by
  have : IsOpenImmersion l := MorphismProperty.of_isPullback h inferInstance
  let r := pullback.snd i k
  have hl : l ≫ f = pullback.fst i k := h.w.symm.trans (Category.id_comp _)
  have he : l ≫ f ≫ i = r ≫ k := by rw [← Category.assoc, hl]; exact pullback.condition
  let q := pushout.desc (f ≫ i) k he
  have h₁ : pushout.inl l r ≫ q = f ≫ i := pushout.inl_desc _ _ _
  have h₂ : pushout.inr l r ≫ q = 𝟙 V ≫ k :=
    (pushout.inr_desc _ _ _).trans (Category.id_comp _).symm
  have h₃ : f ⁻¹ᵁ (i ⁻¹ᵁ k.opensRange) = l.opensRange := by
    rw [← Scheme.Hom.opensRange_pullbackFst, opens_of_cartesian h]
  have h₄ : (𝟙 V) ⁻¹ᵁ (k ⁻¹ᵁ i.opensRange) = r.opensRange := by
    exact (Scheme.Hom.opensRange_pullbackSnd i k).symm
  obtain ⟨ha, hb⟩ := pushoutCharts_isPullback l r q f (𝟙 V) i k h₁ h₂ h₃ h₄
  exact ⟨⟨_, q, _, _, ha, hb⟩⟩

variable (D : Patch i k f)

instance inner_open : IsOpenImmersion D.inside := MorphismProperty.of_isPullback D.inner
  inferInstance
instance outer_open : IsOpenImmersion D.outside := MorphismProperty.of_isPullback D.outer
  inferInstance

theorem covers (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range k) (y : D.src) :
    y ∈ Set.range D.inside ∨ y ∈ Set.range D.outside := by
  change y ∈ D.inside.opensRange ∨ y ∈ D.outside.opensRange
  rw [← opens_of_cartesian D.inner, ← opens_of_cartesian D.outer]
  exact hc (D.down y)

theorem proper [IsProper f] (hc : ∀ x, x ∈ Set.range i ∨ x ∈ Set.range k) :
    IsProper D.down := by
  apply IsZariskiLocalAtTarget.of_openCover (P := @IsProper) (pairCover i k hc)
  intro b
  change Bool at b
  cases b
  · change IsProper (pullback.snd D.down i)
    rw [← D.inner.flip.isoPullback_inv_snd]
    infer_instance
  change IsProper (pullback.snd D.down k)
  rw [← D.outer.flip.isoPullback_inv_snd]
  infer_instance

end Patch

end WP.AlgebraicGeometry.MarkedCurves.SepTree
