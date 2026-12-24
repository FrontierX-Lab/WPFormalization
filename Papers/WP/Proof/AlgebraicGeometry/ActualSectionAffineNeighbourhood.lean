import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! Affine neighbourhoods of the actual section and its inverse image on the actual base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry

/-- The adapted affine neighbourhood can be chosen within the prescribed
curve open and affine base open of the original marking. -/
theorem actualSection_affineNeighbourhood_subordinateMarkedOpen
    {X Y : Scheme.{0}} (f : X ⟶ Y) (σ : Y ⟶ X) [IsClosedImmersion σ]
    (hσ : σ ≫ f = 𝟙 Y) (V : Y.affineOpens) (W₀ : X.Opens) (y : Y)
    (hy : y ∈ V.val) (hW₀ : σ y ∈ W₀) :
    ∃ U : X.affineOpens, σ y ∈ U.val ∧ U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val) ∧
      U.val ≤ W₀ ∧ σ ⁻¹ᵁ U.val ≤ V.val := by
  have hPoint (z : Y) : f (σ z) = z := by rw [← Scheme.Hom.comp_apply, hσ]; rfl
  have hyv : σ y ∈ f ⁻¹ᵁ V.val := by change f (σ y) ∈ V.val; rwa [hPoint]
  obtain ⟨U, hU, hyU, hSub⟩ := exists_isAffineOpen_mem_and_subset (U := f ⁻¹ᵁ V.val ⊓ W₀) ⟨hyv, hW₀⟩
  have hUV : U ≤ f ⁻¹ᵁ V.val := hSub.trans inf_le_left
  have hV := V.property
  let V := V.val
  let W := σ ⁻¹ᵁ U
  have hWV : W ≤ V := fun z hz => by
    have h : f (σ z) ∈ V := hUV hz
    rwa [hPoint] at h
  let w := Y.homOfLE hWV
  let u : U.toScheme ⟶ V.toScheme := IsOpenImmersion.lift V.ι (U.ι ≫ f) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨f x.val, hUV x.property⟩, rfl⟩)
  have hu : u ≫ V.ι = U.ι ≫ f := IsOpenImmersion.lift_fac _ _ _
  let σ₀ : W.toScheme ⟶ U.toScheme := IsOpenImmersion.lift U.ι (W.ι ≫ σ) (by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨σ z.val, z.property⟩, rfl⟩)
  have hσ₀ : σ₀ ≫ U.ι = W.ι ≫ σ := IsOpenImmersion.lift_fac _ _ _
  have hs : σ₀ ≫ u = w := by
    apply (cancel_mono V.ι).mp
    rw [Category.assoc, hu, ← Category.assoc, hσ₀, Category.assoc, hσ, Category.comp_id]
    exact (Scheme.homOfLE_ι Y hWV).symm
  let Z := pullback u w
  let : IsAffine U.toScheme := hU
  let : IsAffine V.toScheme := hV
  let : IsAffine W.toScheme := hU.preimage σ
  let : IsAffine Z := inferInstanceAs (IsAffine (pullback u w))
  let a : Z ⟶ X := pullback.fst u w ≫ U.ι
  let p : Z ⟶ W.toScheme := pullback.snd u w
  let s : W.toScheme ⟶ Z := pullback.lift σ₀ (𝟙 _) (hs.trans (Category.id_comp _).symm)
  have ha : a ≫ f = p ≫ W.ι := by
    change (pullback.fst u w ≫ U.ι) ≫ f = pullback.snd u w ≫ W.ι
    rw [Category.assoc, ← hu, ← Category.assoc, pullback.condition, Category.assoc, Scheme.homOfLE_ι]
  have hd : s ≫ a = W.ι ≫ σ := by
    change s ≫ pullback.fst u w ≫ U.ι = W.ι ≫ σ
    rw [← Category.assoc, pullback.lift_fst, hσ₀]
  let : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst u w ≫ U.ι))
  let U' : X.affineOpens := ⟨a.opensRange, isAffineOpen_opensRange a⟩
  have hy' : σ y ∈ U'.val := by
    let z : W.toScheme := ⟨y, hyU⟩
    refine ⟨s z, ?_⟩
    rw [← Scheme.Hom.comp_apply, hd]
    rfl
  refine ⟨U', hy', ?_, ?_, ?_⟩
  · rintro x ⟨z, rfl⟩
    change σ (f (a z)) ∈ a.opensRange
    refine ⟨s (p z), ?_⟩
    rw [← Scheme.Hom.comp_apply, hd]
    exact congrArg (fun g : Z ⟶ Y => σ (g z)) ha.symm
  · rintro _ ⟨z, rfl⟩
    exact (hSub (pullback.fst u w z).property).2
  · intro z hz
    obtain ⟨t, ht⟩ := hz
    have h : f (a t) = (p t).val := congrArg (fun g : Z ⟶ Y => g t) ha
    rw [ht, hPoint] at h
    exact hWV (h.symm ▸ (p t).property)

/-- Every point of the original closed section has an affine curve neighbourhood
that maps to its actual affine inverse image on the base. -/
theorem actualSection_affineNeighbourhood_exists
    {X Y : Scheme.{0}} (f : X ⟶ Y) (σ : Y ⟶ X) [IsClosedImmersion σ]
    (hσ : σ ≫ f = 𝟙 Y) (y : Y) :
    ∃ U : X.affineOpens, σ y ∈ U.val ∧ U.val ≤ f ⁻¹ᵁ (σ ⁻¹ᵁ U.val) := by
  obtain ⟨V, hV, hy, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := y) trivial
  obtain ⟨U, hU, hf, _, _⟩ := actualSection_affineNeighbourhood_subordinateMarkedOpen f σ hσ ⟨V, hV⟩ ⊤ y hy trivial
  exact ⟨U, hU, hf⟩

end WP.AlgebraicGeometry
