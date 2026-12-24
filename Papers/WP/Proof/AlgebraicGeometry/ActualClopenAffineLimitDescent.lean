import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineTransitionDescent
import Mathlib.AlgebraicGeometry.Noetherian

/-! A literal open whose inverse image is also closed acquires a
complement over a common finite stage of a Noetherian affine-transition
limit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I]
  (D : I ⥤ Scheme.{0}) (c : Cone D)
  [∀ {i j : I} (v : i ⟶ j), IsAffineHom (D.map v)]
  [∀ j, NoetherianSpace ↥(D.obj j)] [CompactSpace ↥c.pt]

/-- The actual inverse image of a finite-stage open descends as a closed
subset if it is closed on the original limit. -/
theorem exists_actualClopen_mapPreimage_at_finiteStage
    (hc : IsLimit c) (i : I) (W : (D.obj i).Opens)
    (hW : IsClosed ((c.π.app i ⁻¹ᵁ W : c.pt.Opens) : Set c.pt)) :
    ∃ (j : I) (u : j ⟶ i), IsClosed ((D.map u ⁻¹ᵁ W : (D.obj j).Opens) : Set (D.obj j)) := by
  let U : c.pt.Opens := c.π.app i ⁻¹ᵁ W
  let V : c.pt.Opens := ⟨(U : Set c.pt)ᶜ, hW.isOpen_compl⟩
  have hV : IsCompact (V : Set c.pt) := U.isOpen.isClosed_compl.isCompact
  have hSup : U ⊔ V = ⊤ := Opens.ext (Set.union_compl_self (U : Set c.pt))
  have hInf : U ⊓ V = ⊥ := Opens.ext (Set.inter_compl_self (U : Set c.pt))
  obtain ⟨j, Vj, _, hRead⟩ := exists_preimage_eq D c hc V hV
  let k := IsCofiltered.min i j
  let vi := IsCofiltered.minToLeft i j
  let vj := IsCofiltered.minToRight i j
  let U₀ := D.map vi ⁻¹ᵁ W
  let V₀ := D.map vj ⁻¹ᵁ Vj
  have hu : c.π.app k ⁻¹ᵁ U₀ = U := by
    change c.π.app k ⁻¹ᵁ (D.map vi ⁻¹ᵁ W) = U
    rw [← Scheme.Hom.comp_preimage, c.w vi]
  have hv : c.π.app k ⁻¹ᵁ V₀ = V := by
    change c.π.app k ⁻¹ᵁ (D.map vj ⁻¹ᵁ Vj) = V
    rw [← Scheme.Hom.comp_preimage, c.w vj, hRead]
  let A (b : Bool) : (D.obj k).Opens := b.rec (U₀ ⊔ V₀) (U₀ ⊓ V₀)
  let B (b : Bool) : (D.obj k).Opens := b.rec ⊤ ⊥
  have H (b : Bool) : c.π.app k ⁻¹ᵁ A b = c.π.app k ⁻¹ᵁ B b := by
    cases b
    · change c.π.app k ⁻¹ᵁ (U₀ ⊔ V₀) = c.π.app k ⁻¹ᵁ ⊤
      rw [Scheme.Hom.preimage_sup, hu, hv, hSup, Scheme.Hom.preimage_top]
    · change c.π.app k ⁻¹ᵁ (U₀ ⊓ V₀) = c.π.app k ⁻¹ᵁ ⊥
      rw [Scheme.Hom.preimage_inf, hu, hv, hInf, Scheme.Hom.preimage_bot]
  have _ (_ : Bool) {i j : I} (v : i ⟶ j) : IsAffineHom (D.map v) := inferInstance
  obtain ⟨l, u, h⟩ := exists_finiteCompactOpenEqualities_descend_on_affineTransitionLimit
    (fun _ : Bool ↦ D) (fun _ ↦ c) (fun _ ↦ hc) k A B
    (fun b ↦ NoetherianSpace.isCompact _) (fun b ↦ NoetherianSpace.isCompact _) H
  have h₁ : (D.map u ⁻¹ᵁ U₀) ⊔ (D.map u ⁻¹ᵁ V₀) = ⊤ := by
    have h' : D.map u ⁻¹ᵁ (U₀ ⊔ V₀) = D.map u ⁻¹ᵁ ⊤ := h false
    rwa [Scheme.Hom.preimage_sup, Scheme.Hom.preimage_top] at h'
  have h₂ : (D.map u ⁻¹ᵁ U₀) ⊓ (D.map u ⁻¹ᵁ V₀) = ⊥ := by
    have h' : D.map u ⁻¹ᵁ (U₀ ⊓ V₀) = D.map u ⁻¹ᵁ ⊥ := h true
    rwa [Scheme.Hom.preimage_inf, Scheme.Hom.preimage_bot] at h'
  have hCompl : IsCompl (D.map u ⁻¹ᵁ U₀) (D.map u ⁻¹ᵁ V₀) :=
    ⟨disjoint_iff_inf_le.mpr h₂.le, codisjoint_iff_le_sup.mpr h₁.ge⟩
  refine ⟨l, u ≫ vi, ?_⟩
  rw [Functor.map_comp, Scheme.Hom.comp_preimage]
  change IsClosed ((D.map u ⁻¹ᵁ U₀ : (D.obj l).Opens) : Set (D.obj l))
  have hEq : ((D.map u ⁻¹ᵁ U₀ : (D.obj l).Opens) : Set (D.obj l)) =
      ((D.map u ⁻¹ᵁ V₀ : (D.obj l).Opens) : Set (D.obj l))ᶜ :=
    eq_compl_iff_isCompl.mpr (hCompl.map Opens.frameHom)
  rw [hEq]
  exact (D.map u ⁻¹ᵁ V₀).isOpen.isClosed_compl

end WP.AlgebraicGeometry.MarkedCurves
