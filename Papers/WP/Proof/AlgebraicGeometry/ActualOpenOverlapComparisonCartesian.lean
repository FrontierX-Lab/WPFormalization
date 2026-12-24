import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOpenOverlapIsoDescent

/-! The comparison from the original literal open to its refined stage
model is itself the exact Cartesian base extension of that model. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem openEqIso_hom_ι {X : Scheme.{0}} {U V : X.Opens} (h : U = V) :
    (eqToIso (congrArg (fun W : X.Opens ↦ W.toScheme) h)).hom ≫ V.ι = U.ι := by
  cases h
  simp

variable {I : Type} [Category.{0} I] {S A : Scheme.{0}}
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S) (p : A ⟶ S)
  (c : Cone D) (q : c.pt ⟶ S) (hq : ∀ i, c.π.app i ≫ t.app i = q)

private abbrev P := actualBaseChangedAffineTransitionDiagram D t p
private abbrev C := actualBaseChangedAffineTransitionCone D t p c q hq

/-- The original overlap square over its refined base stage is Cartesian. -/
theorem actualBaseChangedOpenOverlap_refinementMap_isPullback {i j : I}
    (u : j ⟶ i) (W : (pullback (t.app i) p).Opens) :
    let V₀ := (C D t p c q hq).π.app i ⁻¹ᵁ W
    let V₁ := (P D t p).map u ⁻¹ᵁ W
    IsPullback (V₀.ι ≫ pullback.fst q p)
      (actualBaseChangedOpenOverlap_refinementMap D t p c q hq u W)
      (c.π.app j) (V₁.ι ≫ pullback.fst (t.app j) p) := by
  let V₀ := (C D t p c q hq).π.app i ⁻¹ᵁ W
  let V₁ := (P D t p).map u ⁻¹ᵁ W
  let g := (C D t p c q hq).π.app j
  have h : V₀ = g ⁻¹ᵁ V₁ := by
    change (C D t p c q hq).π.app i ⁻¹ᵁ W = g ⁻¹ᵁ ((P D t p).map u ⁻¹ᵁ W)
    rw [← Scheme.Hom.comp_preimage, (C D t p c q hq).w]
  let e : V₀.toScheme ≅ (g ⁻¹ᵁ V₁).toScheme := eqToIso (congrArg (fun W ↦ W.toScheme) h)
  have H : e.hom ≫ (g ⁻¹ᵁ V₁).ι = V₀.ι := openEqIso_hom_ι h
  let a := actualBaseChangedOpenOverlap_refinementMap D t p c q hq u W
  have ha : e.hom ≫ (g ∣_ V₁) = a := by
    apply (cancel_mono V₁.ι).mp
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc, H]
    exact (g.resLE_comp_ι _).symm
  exact (actualBaseChangedOverlapOpen_limit_isPullback D t p c q hq j V₁).of_iso'
    e (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id, ← Category.assoc, H])
    (by rw [Iso.refl_hom, Category.comp_id]; exact ha)
    (by simp) (Category.comp_id (V₁.ι ≫ pullback.fst (t.app j) p)).symm

end WP.AlgebraicGeometry.MarkedCurves
