import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedLineMapDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionCoordinates

/-! Actual local line isomorphisms glue when their true restrictions
agree with a common comparison on an original dense open. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Gluing

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} [IsReduced X] (V : X.Opens) [QuasiCompact V.ι]

set_option maxHeartbeats 1400000 in
-- Restrict through the actual dense open immersion and its exact open section isomorphism.
/-- The original structural coefficients on any open are detected on
its genuine intersection with an original dense open. -/
theorem actualDenseOpenStructureRestriction_injective (hDense : Dense (V : Set X)) (U : X.Opens) :
    Function.Injective ((X.presheaf.map
      (homOfLE (show V ⊓ U ≤ U from inf_le_right)).op).hom) := by
  let f := V.ι
  let W := f ⁻¹ᵁ U
  let _ : IsDominant f := ⟨by
    change Dense (Set.range V.ι)
    rw [Scheme.Opens.range_ι]
    exact hDense⟩
  let _ : IsSchemeTheoreticallyDominant f := IsSchemeTheoreticallyDominant.of_isDominant f
  have hImg : f ''ᵁ W = V ⊓ U := by rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι]
  have hApp :
      Function.Injective (f.app U ≫ (f.appIso W).inv : Γ(X, U) ⟶ Γ(X, f ''ᵁ W)) :=
    (ConcreteCategory.bijective_of_isIso (f.appIso W).inv).injective.comp (f.app_injective U)
  have hh : f.app U ≫ (f.appIso W).inv = X.presheaf.map
      (homOfLE (show f ''ᵁ W ≤ U from hImg ▸ inf_le_right)).op := by
    rw [← Scheme.Hom.appLE_eq_app]
    exact Scheme.Hom.appLE_appIso_inv f le_rfl
  rw [hh] at hApp
  have hTransport (P : X.Opens) (hP : f ''ᵁ W = P) (hle : P ≤ U) :
      Function.Injective ((X.presheaf.map (homOfLE hle).op).hom) := by
    subst P
    exact hApp
  exact hTransport (V ⊓ U) hImg inf_le_right

set_option maxHeartbeats 1100000 in
-- Read both genuine sections in their original local unit frame before restriction.
/-- The true sections of a framed module on an original open are
detected on its intersection with the actual dense open. -/
theorem actualDenseOpenFramedSectionsRestriction_injective (hDense : Dense (V : Set X))
    (M : X.Modules) (U : X.Opens)
    (a : M.over U ≅ SheafOfModules.unit (X.ringCatSheaf.over U)) :
    Function.Injective (M.val.map (homOfLE (show V ⊓ U ≤ U from inf_le_right)).op) := by
  intro x y h
  let k : V ⊓ U ≤ U := inf_le_right
  have hx := actualOpenFrameSections_restrict a le_rfl k x
  have hy := actualOpenFrameSections_restrict a le_rfl k y
  apply (actualOpenFrameSections a le_rfl).injective
  apply actualDenseOpenStructureRestriction_injective V hDense U
  exact hx.symm.trans (congrArg (actualOpenFrameSections a (k.trans le_rfl)) h |>.trans hy)

omit [IsReduced X] in
private theorem homSection_restrict_comp (M N : X.Modules) {U W Z : X.Opens}
    (h : W ≤ U) (k : Z ≤ W) (s : HomSection X M N U) :
    restrict X M N k (restrict X M N h s) = restrict X M N (k.trans h) s := by
  change (homSheaf X M N).val.map (homOfLE k).op
      ((homSheaf X M N).val.map (homOfLE h).op s) = _
  exact ((homSheaf X M N).val.map_comp_apply (homOfLE h).op (homOfLE k).op s).symm

set_option maxHeartbeats 1400000 in
-- Check the actual compatibility on intersections inside the original dense open.
/-- True local line comparisons which coincide with an actual dense
open comparison glue to a genuine global module isomorphism. -/
theorem exists_actualLineIso_of_denseOpenLocalComparisons (hDense : Dense (V : Set X))
    (M N : X.Modules)
    (b : M.over V ≅ N.over V) {ι : Type} (O : ι → X.Opens) (hO : iSup O = ⊤)
    (e : ∀ i, M.over (O i) ≅ N.over (O i))
    (a : ∀ i j, (homSheaf X M N).over (O i ⊓ O j) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (O i ⊓ O j)))
    (h : ∀ i, restrict X M N (inf_le_right : V ⊓ O i ≤ O i) (e i).hom =
      restrict X M N (inf_le_left : V ⊓ O i ≤ V) b.hom) :
    ∃ E : M ≅ N, ∀ i, E.hom.over (O i) = (e i).hom := by
  apply exists_globalIso X M N O hO e
  intro i j
  let U := O i ⊓ O j
  let U₁ := V ⊓ O i
  let U₂ := V ⊓ O j
  let k : V ⊓ U ≤ U := inf_le_right
  let k₁ : V ⊓ U ≤ U₁ := inf_le_inf_left _ inf_le_left
  let k₂ : V ⊓ U ≤ U₂ := inf_le_inf_left _ inf_le_right
  have H₁ := congrArg (restrict X M N k₁) (h i)
  have H₂ := congrArg (restrict X M N k₂) (h j)
  apply actualDenseOpenFramedSectionsRestriction_injective V hDense (homSheaf X M N) U (a i j)
  change restrict X M N k (restrict X M N inf_le_left (e i).hom) =
    restrict X M N k (restrict X M N inf_le_right (e j).hom)
  rw [homSection_restrict_comp M N, homSection_restrict_comp M N]
  rw [homSection_restrict_comp M N, homSection_restrict_comp M N] at H₁ H₂
  exact H₁.trans H₂.symm

end WP.AlgebraicGeometry.MarkedCurves
