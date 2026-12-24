import Papers.WP.Proof.AlgebraicGeometry.ActualSocleReducedChart
import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicDominanceFromAffineTests
import Papers.WP.Proof.AlgebraicGeometry.ActualSchematicImageDominance

/-! Generation on a fibre product over any separated scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open SocleCover

variable {X X₀ T S Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
local notation "SB" => Spec (CommRingCat.of B)
local notation "SA" => Spec (CommRingCat.of A)

variable [Algebra A B]

theorem generates_on_pullback {C D : Type} [CommRing C] [CommRing D]
    [X.IsSeparated] {u : Spec (CommRingCat.of C) ⟶ X} {v : Spec (CommRingCat.of D) ⟶ X}
    {m : C →+* B} {n : D →+* B}
    (h : IsPullback (Spec.map (CommRingCat.ofHom m)) (Spec.map (CommRingCat.ofHom n)) u v)
    (G : Subalgebra A B) (hm : ∀ c, m c ∈ G) (hn : ∀ d, n d ∈ G) : G = ⊤ := by
  let d := Spec.map (CommRingCat.ofHom G.val.toRingHom)
  let : IsSchemeTheoreticallyDominant d :=
    actualSpecMap_isSchemeTheoreticallyDominant G.val.toRingHom Subtype.val_injective
  let m' := Spec.map (CommRingCat.ofHom (m.codRestrict G hm))
  let n' := Spec.map (CommRingCat.ofHom (n.codRestrict G hn))
  have h₁ : d ≫ m' = Spec.map (CommRingCat.ofHom m) := by
    unfold d m'
    rw [← Spec.map_comp]
    rfl
  have h₂ : d ≫ n' = Spec.map (CommRingCat.ofHom n) := by
    unfold d n'
    rw [← Spec.map_comp]
    rfl
  have he : m' ≫ u = n' ≫ v := by
    apply actual_eq_of_schemeTheoreticallyDominant_over_isSeparated d (terminal.from X)
    · exact terminal.hom_ext _ _
    rw [← Category.assoc, ← Category.assoc, h₁, h₂, h.w]
  let l := h.lift m' n' he
  have hl : d ≫ l = 𝟙 _ := by
    apply h.hom_ext
    · rw [Category.assoc, show l ≫ _ = m' from h.lift_fst _ _ _, h₁, Category.id_comp]
    rw [Category.assoc, show l ≫ _ = n' from h.lift_snd _ _ _, h₂, Category.id_comp]
  have hr : Spec.preimage l ≫ CommRingCat.ofHom G.val.toRingHom = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_id]
    exact hl
  apply top_unique
  intro b _
  have hb : ((Spec.preimage l).hom b : B) = b :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hr) b
  exact hb ▸ ((Spec.preimage l).hom b).property

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
