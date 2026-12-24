import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.Topology.Connected.Clopen

/-! Disconnectedness of the actual affine-transition limit is witnessed by
an actual clopen partition on a finite stage of that scheme diagram. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsCofiltered I] (D : I ⥤ Scheme.{0})
  (c : Cone D) (hc : IsLimit c) [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]

include hc

/-- A compact open whose original inverse image is empty is already empty
on a later actual stage of the given diagram. -/
theorem exists_actualFiniteStage_map_eq_bot_of_isCompact {i : I} (U : (D.obj i).Opens)
    (hU : IsCompact (U : Set (D.obj i))) (h : c.π.app i ⁻¹ᵁ U = ⊥) :
    ∃ (j : I) (u : j ⟶ i), D.map u ⁻¹ᵁ U = ⊥ := by
  have h' : c.π.app i ⁻¹ᵁ U = c.π.app i ⁻¹ᵁ ⊥ := by
    rw [h, Scheme.Hom.preimage_bot]
  obtain ⟨j, v, hv⟩ := exists_map_preimage_eq_map_preimage D c hc hU
    (show IsCompact ((⊥ : (D.obj i).Opens) : Set (D.obj i)) from isCompact_empty) h'
  exact ⟨j, v, hv.trans (Scheme.Hom.preimage_bot (D.map v))⟩

variable [∀ i : I, CompactSpace ↥(D.obj i)] [∀ i : I, QuasiSeparatedSpace ↥(D.obj i)]

set_option maxHeartbeats 550000 in
-- Each comparison retains the actual limit projection to the stage.
/-- Both sides of a nontrivial clopen partition of the original limit descend
simultaneously as a nontrivial clopen partition of a finite stage. -/
theorem exists_actualFiniteStage_clopenPartition {U V : c.pt.Opens}
    (hUC : IsCompact (U : Set c.pt)) (hVC : IsCompact (V : Set c.pt))
    (hSup : U ⊔ V = ⊤) (hInf : U ⊓ V = ⊥)
    (hU : U ≠ ⊥) (hV : V ≠ ⊥) :
    ∃ (k : I) (A B : (D.obj k).Opens),
      A ⊔ B = ⊤ ∧ A ⊓ B = ⊥ ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧
      c.π.app k ⁻¹ᵁ A = U ∧ c.π.app k ⁻¹ᵁ B = V := by
  obtain ⟨i, A, hAC, hA⟩ := exists_preimage_eq D c hc U hUC
  obtain ⟨j, B, hBC, hB⟩ := exists_preimage_eq D c hc V hVC
  let m := IsCofiltered.min i j
  let u := IsCofiltered.minToLeft i j
  let v := IsCofiltered.minToRight i j
  let A' := D.map u ⁻¹ᵁ A
  let B' := D.map v ⁻¹ᵁ B
  have hA' : c.π.app m ⁻¹ᵁ A' = U := by
    change c.π.app m ⁻¹ᵁ D.map u ⁻¹ᵁ A = U
    rw [← Scheme.Hom.comp_preimage, c.w, hA]
  have hB' : c.π.app m ⁻¹ᵁ B' = V := by
    change c.π.app m ⁻¹ᵁ D.map v ⁻¹ᵁ B = V
    rw [← Scheme.Hom.comp_preimage, c.w, hB]
  have hCover : c.π.app m ⁻¹ᵁ (A' ⊔ B') = ⊤ := by
    rw [Scheme.Hom.preimage_sup, hA', hB', hSup]
  obtain ⟨l, w, hw⟩ := exists_map_eq_top D c hc (A' ⊔ B') hCover
  let A'' := D.map w ⁻¹ᵁ A'
  let B'' := D.map w ⁻¹ᵁ B'
  have hCover' : A'' ⊔ B'' = ⊤ := by
    rw [← Scheme.Hom.preimage_sup]
    exact hw
  have hA'' : c.π.app l ⁻¹ᵁ A'' = U := by
    change c.π.app l ⁻¹ᵁ D.map w ⁻¹ᵁ A' = U
    rw [← Scheme.Hom.comp_preimage, c.w, hA']
  have hB'' : c.π.app l ⁻¹ᵁ B'' = V := by
    change c.π.app l ⁻¹ᵁ D.map w ⁻¹ᵁ B' = V
    rw [← Scheme.Hom.comp_preimage, c.w, hB']
  have hC : IsCompact (↑(A'' ⊓ B'') : Set (D.obj l)) :=
    ((D.map w).isCompact_preimage ((D.map u).isCompact_preimage hAC)).inter_of_isOpen
      ((D.map w).isCompact_preimage ((D.map v).isCompact_preimage hBC)) A''.isOpen B''.isOpen
  have hDisj : c.π.app l ⁻¹ᵁ (A'' ⊓ B'') = ⊥ := by
    rw [Scheme.Hom.preimage_inf, hA'', hB'', hInf]
  obtain ⟨k, z, hz⟩ := exists_actualFiniteStage_map_eq_bot_of_isCompact D c hc _ hC hDisj
  let Z₀ := D.map z ⁻¹ᵁ A''
  let Z₁ := D.map z ⁻¹ᵁ B''
  have hZ₀ : c.π.app k ⁻¹ᵁ Z₀ = U := by
    change c.π.app k ⁻¹ᵁ D.map z ⁻¹ᵁ A'' = U
    rw [← Scheme.Hom.comp_preimage, c.w, hA'']
  have hZ₁ : c.π.app k ⁻¹ᵁ Z₁ = V := by
    change c.π.app k ⁻¹ᵁ D.map z ⁻¹ᵁ B'' = V
    rw [← Scheme.Hom.comp_preimage, c.w, hB'']
  refine ⟨k, Z₀, Z₁, ?_, ?_, ?_, ?_, hZ₀, hZ₁⟩
  · change D.map z ⁻¹ᵁ A'' ⊔ D.map z ⁻¹ᵁ B'' = ⊤
    rw [← Scheme.Hom.preimage_sup, hCover', Scheme.Hom.preimage_top]
  · change D.map z ⁻¹ᵁ A'' ⊓ D.map z ⁻¹ᵁ B'' = ⊥
    rw [← Scheme.Hom.preimage_inf]
    exact hz
  · intro h
    exact hU (by rw [← hZ₀, h, Scheme.Hom.preimage_bot])
  · intro h
    exact hV (by rw [← hZ₁, h, Scheme.Hom.preimage_bot])

end WP.AlgebraicGeometry.MarkedCurves
