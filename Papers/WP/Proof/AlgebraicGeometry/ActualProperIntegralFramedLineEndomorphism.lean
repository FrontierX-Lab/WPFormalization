import Papers.WP.Proof.AlgebraicGeometry.ActualProperConnectedGroundConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneEndomorphismUnit
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleFrameCoefficientDetection
import Papers.WP.Proof.AlgebraicGeometry.ActualOpenModuleRestriction

/-! On a proper integral geometric component, every nonzero endomorphism
of a genuinely framed line has unit coefficient on every original frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.Gluing WP.Geometry.ModuleHomSheaf.LineFrame

namespace WP.AlgebraicGeometry.MarkedCurves

private abbrev openUnit {X : Scheme.{0}} (U : X.Opens) :=
  SheafOfModules.unit (X.ringCatSheaf.over U)

set_option maxHeartbeats 1250000 in
-- Read the whole endomorphism as a scalar before restricting its actual frame.
/-- A nonunit local coefficient implies that the whole line endomorphism vanishes. -/
theorem actualProperIntegralLineEndomorphism_zero_of_nonunit_coefficient
    {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (L : X.Modules) {ι : Type} (O : ι → X.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ openUnit (O i))
    (W : X.Opens) (b : L.over W ≅ openUnit W) (a : L ⟶ L)
    (ha : ¬ IsUnit (actualSingleFrameMorphismCoefficient W b b a)) : a = 0 := by
  let E := actualRankOneEndomorphismUnitIso L O hO F
  let r : Γ(X, ⊤) := E.hom.app ⊤ (a.over ⊤)
  have hTop : r • (𝟙 (L.over ⊤) : HomSection X L L ⊤) = a.over ⊤ := by
    exact congrArg (fun e : homSheaf X L L ⟶ homSheaf X L L =>
      e.app ⊤ (a.over ⊤)) E.hom_inv_id
  let ρ := openCoefficientRestriction (X := X) (show W ≤ ⊤ from le_top)
  have hW : ρ r • (𝟙 (L.over W) : HomSection X L L W) = a.over W := by
    have h := congrArg (restrict X L L (show W ≤ ⊤ from le_top)) hTop
    rw [restrict_smul, restrict_identity, restrict_over] at h
    exact h
  have hCoeff : actualSingleFrameMorphismCoefficient W b b a = ρ r := by
    let E₁ := actualOpenFrameSections b le_rfl
    let J := op (Over.mk (homOfLE (le_rfl : W ≤ W)))
    change E₁ ((a.over W).val.app (op (Over.mk (homOfLE (le_rfl : W ≤ W)))) (E₁.symm 1)) = _
    rw [← hW, WP.Geometry.ModuleHomSheaf.smul_app X L L W (ρ r) _ J (E₁.symm 1)]
    change E₁ (X.presheaf.map (homOfLE (le_rfl : W ≤ W)).op (ρ r) • E₁.symm 1) = _
    have hId : (homOfLE (le_rfl : W ≤ W)).op = 𝟙 (op W) := Subsingleton.elim _ _
    rw [hId, X.presheaf.map_id, map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
    exact CommRingCat.id_apply _ _
  let _ : ConnectedSpace ↥X := inferInstance
  obtain ⟨k, hk⟩ := (actualProperConnectedReduced_groundConstants_bijective q).surjective r
  have hk₀ : k = 0 := by
    by_contra hk₀
    apply ha
    rw [hCoeff, ← hk]
    exact ((isUnit_iff_ne_zero.mpr hk₀).map (GroundSections.constants q).hom).map ρ
  have hr : r = 0 := by rw [← hk, hk₀, map_zero]
  apply (globalHomEquiv X L L).symm.injective
  change a.over (⊤ : X.Opens) = (0 : L ⟶ L).over (⊤ : X.Opens)
  rw [← hTop, hr, zero_smul]
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  rfl

end WP.AlgebraicGeometry.MarkedCurves
