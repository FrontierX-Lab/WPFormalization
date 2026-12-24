import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDropUnchanged
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLineFibreLift
import Papers.WP.Proof.AlgebraicGeometry.ActualProperMarkedCurveValuativeExtension
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenComparisonGluing

/-! Extension of the inverse of a proper map through an omitted valuation point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open WP.Geometry.Prestable StableMarkedFamilyOver

local notation:max "pt " R:max => Spec (CommRingCat.of R)
local notation "M" => StableMarkedFamilyOver (pt ℂ)

variable {S T X Y U V : Scheme.{0}} {g n : ℕ}

open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints

variable {K : Type} [Field K] {W Z : Scheme.{0}}
local notation "L" => projectiveLine K
local notation "π" => NonzeroProjectiveLine.lineStructureMorphism K


open TopologicalSpace WP.Geometry.ComponentStability WP.AlgebraicGeometry.CurveGenus
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange

local notation "P" => Scheme.Modules.pullback

open SepTree.Cutting

theorem Away.section_glue {c : X ⟶ Y} {s : S ⟶ Y}
    (h : Away c s) (B U : Y.Opens) (hB : ∀ y ∈ B, y ∉ Set.range s) (hc : ⊤ ≤ B ⊔ U)
    (a : B.toScheme ⟶ X) (ha : a ≫ c = B.ι)
    (b : U.toScheme ⟶ X) (hb : b ≫ c = U.ι) :
    ∃ i : Y ⟶ X, i ≫ c = 𝟙 _ := by
  have he : Y.homOfLE (show B ⊓ U ≤ B from inf_le_left) ≫ a =
      Y.homOfLE (show B ⊓ U ≤ U from inf_le_right) ≫ b := by
    apply h
    · rw [Category.assoc, Category.assoc, ha, hb, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
    intro w
    rw [← Scheme.Hom.comp_apply, Category.assoc, ha, Scheme.homOfLE_ι]
    exact hB _ w.property.1
  obtain ⟨k,hk,hl⟩ := actualTwoOpenComparison_glue le_top le_top hc a b he
  refine ⟨Y.topIso.inv ≫ k,?_⟩
  have hd : k ≫ c = (⊤ : Y.Opens).ι := by
    apply actualTwoOpenComparison_ext le_top le_top hc
    · rw [← Category.assoc, hk, ha, Scheme.homOfLE_ι]
    rw [← Category.assoc, hl, hb, Scheme.homOfLE_ι]
  rw [Category.assoc, hd]
  exact Y.topIso.inv_hom_id

set_option maxHeartbeats 1000000 in
-- Use the actual inverse on the punctured open in the valuation extension criterion.
theorem Away.section_of_valuation {c : X ⟶ Y} {s : S ⟶ Y}
    [IsProper c] [IsClosedImmersion s] [IsReduced Y] [Y.IsSeparated] [Surjective c]
    (h : Away c s) (hd : Dense (Set.range s)ᶜ)
    (U : Y.Opens) [IsIntegral U.toScheme] (z : U.toScheme)
    [ValuationRing (U.toScheme.presheaf.stalk z)] (hz : Set.range s = {U.ι z}) :
    ∃ i : Y ⟶ X, i ≫ c = 𝟙 _ := by
  let B : Y.Opens := ⟨(Set.range s)ᶜ,s.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  let _ : Mono (c ∣_ B) := h.mono B (fun _ hy => hy)
  let _ : IsClosedImmersion (c ∣_ B) :=
    (IsClosedImmersion.iff_isProper_and_mono _).mpr ⟨inferInstance,inferInstance⟩
  let _ : Surjective (c ∣_ B) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict c B).flip
      (inferInstance : Surjective c)
  let _ := isIso_of_isClosedImmersion_of_surjective (c ∣_ B)
  let a := inv (c ∣_ B) ≫ (c ⁻¹ᵁ B).ι
  have ha : a ≫ c = B.ι := by
    unfold a
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let V := U.ι ⁻¹ᵁ B
  let l := U.ι ∣_ B
  let f : U.toScheme.PartialMap X :=
    ⟨V,hd.preimage U.ι.isOpenEmbedding.isOpenMap,l ≫ a⟩
  have hf : f.hom ≫ c = f.domain.ι ≫ U.ι := by
    change (l ≫ a) ≫ c = V.ι ≫ U.ι
    rw [Category.assoc, ha]
    exact morphismRestrict_ι _ _
  have hf' (w : U.toScheme) (hw : w ≠ z) : w ∈ f.domain := by
    change U.ι w ∉ Set.range s
    rw [hz]
    exact fun e => hw (U.ι.isOpenEmbedding.injective e)
  obtain ⟨b,_,hb⟩ := exists_actualProperExtension_at_omittedValuationPoint U.ι c f hf z hf'
  refine h.section_glue B U (fun _ hy => hy) ?_ a ha b hb
  intro y _
  by_cases hy : y ∈ Set.range s
  · rw [hz] at hy
    change y = U.ι z at hy
    exact Or.inr (hy.symm ▸ z.property)
  exact Or.inl hy

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
