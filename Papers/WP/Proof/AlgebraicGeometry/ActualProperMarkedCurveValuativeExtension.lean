import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.ValuativeCriterion

/-! The original rational chart extends across an omitted valuation point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X Y S : Scheme.{0}}

set_option maxHeartbeats 1450000 in
-- The partial map and its valuative extension have the same actual function-field map.
/-- A rational map given on the actual complement of a valuation point
extends over that point when the target is proper over the ground scheme. -/
theorem exists_actualProperExtension_at_omittedValuationPoint [IsIntegral X] [S.IsSeparated]
    (qX : X ⟶ S) (qY : Y ⟶ S) [IsProper qY]
    (f : X.PartialMap Y) (hOver : f.hom ≫ qY = f.domain.ι ≫ qX)
    (z : X) [ValuationRing (X.presheaf.stalk z)]
    (hDomain : ∀ x : X, x ≠ z → x ∈ f.domain) :
    ∃ G : X ⟶ Y, f.domain.ι ≫ G = f.hom ∧ G ≫ qY = qX := by
  let : Y.IsSeparated := ⟨by rw [← terminal.comp_from qY]; infer_instance⟩
  let k := genericPoint X
  let j := Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk z) X.functionField))
  have hk : k ∈ f.domain :=
    (genericPoint_specializes _).mem_open f.domain.2 f.dense_domain.nonempty.choose_spec
  have hj : j ≫ X.fromSpecStalk z = X.fromSpecStalk k :=
    Scheme.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes z)
  have hGeneric : f.fromFunctionField ≫ qY = X.fromSpecStalk k ≫ qX := by
    change (f.domain.fromSpecStalkOfMem k hk ≫ f.hom) ≫ qY = _
    rw [Category.assoc, hOver, ← Category.assoc, f.domain.fromSpecStalkOfMem_ι]
  have hSquare : f.fromFunctionField ≫ qY = j ≫ X.fromSpecStalk z ≫ qX := by
    rw [← Category.assoc, hj, hGeneric]
  let Q : ValuativeCommSq qY := {
    R := X.presheaf.stalk z
    K := X.functionField
    i₁ := f.fromFunctionField
    i₂ := X.fromSpecStalk z ≫ qX
    commSq := ⟨hSquare⟩ }
  have hCriterion : ValuativeCriterion qY := by
    have h : IsProper qY := inferInstance
    rw [IsProper.eq_valuativeCriterion] at h
    exact h.1.1.1
  obtain ⟨g,hg,hgOver⟩ := (hCriterion.existence Q).exists_lift
  change j ≫ g = f.fromFunctionField at hg
  change g ≫ qY = X.fromSpecStalk z ≫ qX at hgOver
  let L := Scheme.PartialMap.ofFromSpecStalk qX qY g hgOver
  have hz : z ∈ L.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk qX qY g hgOver
  have hkL : k ∈ L.domain := (genericPoint_specializes z).mem_open L.domain.2 hz
  have hLocal : L.domain.fromSpecStalkOfMem k hkL = j ≫ L.domain.fromSpecStalkOfMem z hz := by
    apply (cancel_mono L.domain.ι).mp
    rw [L.domain.fromSpecStalkOfMem_ι, Category.assoc, L.domain.fromSpecStalkOfMem_ι, hj]
  have hL : L.fromFunctionField = f.fromFunctionField := by
    change L.domain.fromSpecStalkOfMem k hkL ≫ L.hom = _
    rw [hLocal, Category.assoc]
    have h : L.domain.fromSpecStalkOfMem z hz ≫ L.hom = g :=
      Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk qX qY g hgOver
    rw [h, hg]
  have hR : L.toRationalMap = f.toRationalMap := by
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    simpa only [Scheme.RationalMap.fromFunctionField_toRationalMap] using hL
  let H := f.toRationalMap
  have hFull : H.domain = ⊤ := by
    apply top_unique
    intro x _
    by_cases hx : x = z
    · subst x
      exact Scheme.RationalMap.mem_domain.mpr ⟨L,hz,hR⟩
    · exact f.le_domain_toRationalMap (hDomain x hx)
  let : IsIso H.domain.ι := by
    rw [hFull]
    change IsIso X.topIso.hom
    infer_instance
  let G := inv H.domain.ι ≫ H.toPartialMap.hom
  have hInc : f.domain.ι ≫ inv H.domain.ι = X.homOfLE f.le_domain_toRationalMap := by
    apply (cancel_mono H.domain.ι).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Scheme.homOfLE_ι]
  have hExtend : f.domain.ι ≫ G = f.hom := by
    change f.domain.ι ≫ inv H.domain.ι ≫ H.toPartialMap.hom = f.hom
    rw [← Category.assoc, hInc]
    exact f.toPartialMap_toRationalMap_restrict
  let : IsDominant f.domain.ι :=
    ⟨by simpa only [DenseRange, Scheme.Opens.range_ι] using f.dense_domain⟩
  refine ⟨G,hExtend,?_⟩
  apply ext_of_isDominant f.domain.ι
  rw [← Category.assoc, hExtend, hOver]

/-- An isomorphism of two dense actual open curves with one omitted
valuation point on either side extends to the original proper curves. -/
theorem exists_actualProperIso_of_openIso_and_omittedValuationPoints
    [IsIntegral X] [IsIntegral Y] [S.IsSeparated]
    (qX : X ⟶ S) (qY : Y ⟶ S) [IsProper qX] [IsProper qY]
    (U : X.Opens) (V : Y.Opens) (hDenseU : Dense (U : Set X)) (hDenseV : Dense (V : Set Y))
    (x : X) (y : Y) [ValuationRing (X.presheaf.stalk x)] [ValuationRing (Y.presheaf.stalk y)]
    (hU : ∀ a : X, a ≠ x → a ∈ U) (hV : ∀ b : Y, b ≠ y → b ∈ V)
    (e : U.toScheme ≅ V.toScheme) (hOver : e.hom ≫ V.ι ≫ qY = U.ι ≫ qX) :
    ∃ E : X ≅ Y, E.hom ≫ qY = qX ∧ U.ι ≫ E.hom = e.hom ≫ V.ι := by
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from qX]; infer_instance⟩
  let : Y.IsSeparated := ⟨by rw [← terminal.comp_from qY]; infer_instance⟩
  let f : X.PartialMap Y := ⟨U,hDenseU,e.hom ≫ V.ι⟩
  let g : Y.PartialMap X := ⟨V,hDenseV,e.inv ≫ U.ι⟩
  have hFOver : f.hom ≫ qY = f.domain.ι ≫ qX := by simpa [f, Category.assoc] using hOver
  have hGOver : g.hom ≫ qX = g.domain.ι ≫ qY := by
    change (e.inv ≫ U.ι) ≫ qX = V.ι ≫ qY
    rw [Category.assoc, ← hOver, Iso.inv_hom_id_assoc]
  obtain ⟨F, hF, hGround⟩ :=
    exists_actualProperExtension_at_omittedValuationPoint qX qY f hFOver x hU
  obtain ⟨G,hG,_⟩ := exists_actualProperExtension_at_omittedValuationPoint qY qX g hGOver y hV
  change U.ι ≫ F = e.hom ≫ V.ι at hF
  change V.ι ≫ G = e.inv ≫ U.ι at hG
  let : IsDominant U.ι := ⟨by simpa only [DenseRange, Scheme.Opens.range_ι] using hDenseU⟩
  let : IsDominant V.ι := ⟨by simpa only [DenseRange, Scheme.Opens.range_ι] using hDenseV⟩
  have hFG : F ≫ G = 𝟙 X := by
    apply ext_of_isDominant U.ι
    rw [← Category.assoc, hF, Category.assoc, hG, Iso.hom_inv_id_assoc, Category.comp_id]
  have hGF : G ≫ F = 𝟙 Y := by
    apply ext_of_isDominant V.ι
    rw [← Category.assoc, hG, Category.assoc, hF, Iso.inv_hom_id_assoc, Category.comp_id]
  exact ⟨⟨F,G,hFG,hGF⟩,hGround,hF⟩

end WP.AlgebraicGeometry.MarkedCurves
