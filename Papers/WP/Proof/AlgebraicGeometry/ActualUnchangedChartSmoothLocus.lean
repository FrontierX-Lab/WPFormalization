import Papers.WP.Proof.AlgebraicGeometry.ActualNoetherianSmoothAtEtaleDescent

/-! Smoothness on an actual unchanged Cartesian chart reaches the original expanded point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

/-- A Cartesian open chart on which the contraction is an isomorphism
retains smoothness of the original curve at the lifted point. -/
theorem actual_mem_smoothLocus_of_unchangedChart {E X Y Z : Scheme.{0}}
    (c : E ⟶ X) (f : X ⟶ Y) [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (c ≫ f)]
    (e : Z ⟶ X) [IsOpenImmersion e] [IsIso (pullback.snd c e)]
    (z : E) (x : Z) (hx : e x = c z) (hSmooth : c z ∈ f.smoothLocus) :
    z ∈ (c ≫ f).smoothLocus := by
  let a := pullback.fst c e
  let b := pullback.snd c e
  obtain ⟨t, ht, hbt⟩ := Scheme.Pullback.exists_preimage_pullback (f := c) (g := e) z x hx.symm
  have h : a ≫ c ≫ f = (b ≫ e) ≫ f := by
    rw [← Category.assoc, pullback.condition (f := c) (g := e)]
  have hs : t ∈ (b ≫ e) ⁻¹ᵁ f.smoothLocus := by
    rw [Scheme.Hom.mem_preimage]
    change e (b t) ∈ f.smoothLocus
    rw [hbt, hx]
    exact hSmooth
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.mem_smoothLocus, ← h] at hs
  have hs' : t ∈ a ⁻¹ᵁ (c ≫ f).smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.mem_smoothLocus]
    exact hs
  rw [Scheme.Hom.mem_preimage] at hs'
  rwa [ht] at hs'

/-- Smoothness on the actual local affine source and target charts is the
smoothness of the original morphism. -/
theorem actual_mem_smoothLocus_of_affineChart {X Y U V : Scheme.{0}}
    (f : X ⟶ Y) [LocallyOfFinitePresentation f] (g : U ⟶ V) [LocallyOfFinitePresentation g]
    (i : U ⟶ X) [IsOpenImmersion i] (j : V ⟶ Y) [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (x : U) (hx : x ∈ g.smoothLocus) : i x ∈ f.smoothLocus := by
  have hx' : x ∈ (g ≫ j).smoothLocus := by
    rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp, CommRingCat.hom_comp]
    exact (RingHom.FormallySmooth.respectsIso.cancel_left_isIso (j.stalkMap (g x)) _).mpr hx
  rw [Scheme.Hom.mem_smoothLocus, ← h] at hx'
  have hg : x ∈ i ⁻¹ᵁ f.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.mem_smoothLocus]
    exact hx'
  exact hg

end WP.AlgebraicGeometry.MarkedCurves
