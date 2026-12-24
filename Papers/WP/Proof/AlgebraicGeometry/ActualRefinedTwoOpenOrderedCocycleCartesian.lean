import Papers.WP.Proof.AlgebraicGeometry.ActualRefinedTwoOpenOrderedCocycle
import Papers.WP.Proof.AlgebraicGeometry.ActualStructureAugmentedCechCartesian
import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleCech

/-! The original two-open cocycle commutes with affine scalar change in the augmented complex. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open WP.AlgebraicGeometry.AffineH1 WP.Geometry.ModuleHomSheaf.UnitPullback
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {X Y : Scheme.{0}}
  (q : X ⟶ Spec (CommRingCat.of R)) (p : Y ⟶ Spec (CommRingCat.of K)) (g : Y ⟶ X)
  (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap R K))))

private abbrev O₀ (Z : Scheme.{0}) := SheafOfModules.unit Z.ringCatSheaf
private abbrev F := (affineGroundModuleSheafFunctor q).obj (O₀ X)
private abbrev G := (affineGroundModuleSheafFunctor p).obj (O₀ Y)

private theorem appLE_restrict {U V : X.Opens} {W : Y.Opens} (h : V ≤ U)
    (i : W ≤ g ⁻¹ᵁ V) (a : Γ(X, U)) :
    g.appLE V W i (actualPoleRestrict h a) =
      actualPoleRestrict (i.trans (g.preimage_mono h)) (g.app U a) := by
  change (X.presheaf.map (homOfLE h).op ≫ g.appLE V W i) a = _
  rw [Scheme.Hom.map_appLE]
  rfl

variable {m : ℕ} (U : Fin m → X.Opens) (hAff : ∀ i, IsAffineOpen (U i))

private theorem cartesianIntersection (s : Fin 2 → Fin m) :
    g ⁻¹ᵁ (⨅ j, U (s j)) = ⨅ j, g ⁻¹ᵁ U (s j) := by
  apply Opens.ext
  change (((Opens.map g.base).obj (⨅ j, U (s j)) : Y.Opens) : Set Y) =
    ((⨅ j, g ⁻¹ᵁ U (s j)) : Y.Opens)
  rw [Opens.map_coe, Opens.coe_iInf, Opens.coe_iInf, Set.preimage_iInter]
  rfl

variable [X.IsSeparated]

private theorem cartesian_orderedOne_readout
    (a : (actualFiniteOrderedCechComplex (F q) U).X 1)
    (s : {s : Fin 2 → Fin m // StrictMono s}) :
    actualStructureAugmentedCechCartesianEquiv q U hAff H 2 ((1 : K) ⊗ₜ[R] a) s =
      g.appLE (⨅ j, U (s.val j)) (⨅ j, g ⁻¹ᵁ U (s.val j))
        (cartesianIntersection g U s.val).ge (a s) := by
  let A := ⨅ j, U (s.val j)
  let B := ⨅ j, g ⁻¹ᵁ U (s.val j)
  have hAB : g ⁻¹ᵁ A = B := cartesianIntersection g U s.val
  change actualGroundPullbackOrderedCechTensor q p g H.w (O₀ X) (O₀ Y)
    (unitPullbackIso g).hom U 1 ((1 : K) ⊗ₜ[R] a) s = _
  rw [actualGroundPullbackOrderedCechTensor_tmul]
  change (G p).obj.map (eqToHom hAB.symm).op
      (actualGroundPullbackSectionTensor q p g H.w (O₀ X) (O₀ Y)
        (unitPullbackIso g).hom A ((1 : K) ⊗ₜ[R] a s)) = _
  rw [actualGroundPullbackSectionTensor_tmul, one_smul, actualGroundPullbackUnitSection_eq]
  rfl

variable (O : Bool → X.Opens) (label : Fin m → Bool) (hU : ∀ i, U i ≤ O (label i))

private abbrev U' (i : Fin m) := g ⁻¹ᵁ U i
private abbrev O' (i : Bool) := g ⁻¹ᵁ O i
private abbrev hU' (i : Fin m) := g.preimage_mono (hU i)

/-- The tensor image of the actual two-open cocycle is represented by the
pullback of the same original overlap function on the Cartesian refinement. -/
theorem actualStructureAugmentedCechCartesianEquiv_refinedTwoOpenCocycle
    (a : Γ(X, O false ⊓ O true)) :
    actualStructureAugmentedCechCartesianEquiv q U hAff H 2
      ((1 : K) ⊗ₜ[R] (actualRefinedTwoOpenOrderedCocycle (F q) O U label hU a).val) =
      (actualRefinedTwoOpenOrderedCocycle (G p) (O' g O) (U' g U) label
        (hU' g U O label hU) (g.app (O false ⊓ O true) a)).val := by
  funext s
  rw [cartesian_orderedOne_readout]
  let i := s.val 0
  let j := s.val 1
  let A := ⨅ k, U (s.val k)
  let B := ⨅ k, g ⁻¹ᵁ U (s.val k)
  have hi : A ≤ U i := iInf_le _ 0
  have hj : A ≤ U j := iInf_le _ 1
  have hi' : B ≤ g ⁻¹ᵁ U i := iInf_le _ 0
  have hj' : B ≤ g ⁻¹ᵁ U j := iInf_le _ 1
  have hAB : B ≤ g ⁻¹ᵁ A := (cartesianIntersection g U s.val).ge
  change g.appLE A B hAB
      ((actualFiniteOrderedCechOneCyclesEquiv (F q) U
        (actualTwoOpenRefinementCocycle (F q) O U label hU a)).val s) =
      (actualFiniteOrderedCechOneCyclesEquiv (G p) (U' g U)
        (actualTwoOpenRefinementCocycle (G p) (O' g O) (U' g U) label
          (hU' g U O label hU) (g.app (O false ⊓ O true) a))).val s
  rw [actualFiniteOrderedCechOneCyclesEquiv_apply, actualFiniteOrderedCechOneCyclesEquiv_apply]
  change g.appLE A B hAB (actualPoleRestrict (le_inf hi hj)
      ((actualTwoOpenRefinementCocycle (F q) O U label hU a).val i j)) =
    actualPoleRestrict (le_inf hi' hj')
      ((actualTwoOpenRefinementCocycle (G p) (O' g O) (U' g U) label
        (hU' g U O label hU) (g.app (O false ⊓ O true) a)).val i j)
  have hCross
      (h : U i ⊓ U j ≤ O false ⊓ O true)
      (h' : g ⁻¹ᵁ U i ⊓ g ⁻¹ᵁ U j ≤ g ⁻¹ᵁ (O false ⊓ O true)) :
      g.appLE A B hAB (actualPoleRestrict (le_inf hi hj) (actualPoleRestrict h a)) =
        actualPoleRestrict (le_inf hi' hj')
          (actualPoleRestrict h' (g.app (O false ⊓ O true) a)) := by
    rw [actualPoleRestrict_comp, actualPoleRestrict_comp, appLE_restrict]
  cases hI : label i <;> cases hJ : label j
  · rw [actualTwoOpenRefinementCocycle_apply_of_same _ _ _ _ _ _ _ _ (hI.trans hJ.symm),
      actualTwoOpenRefinementCocycle_apply_of_same _ _ _ _ _ _ _ _ (hI.trans hJ.symm)]
    simp only [map_zero]
  · rw [actualTwoOpenRefinementCocycle_apply_of_false_true _ _ _ _ _ _ _ _ hI hJ,
      actualTwoOpenRefinementCocycle_apply_of_false_true _ _ _ _ _ _ _ _ hI hJ,
      map_neg, map_neg, map_neg]
    let h : U i ⊓ U j ≤ O false ⊓ O true :=
      le_inf (inf_le_left.trans (hI ▸ hU i)) (inf_le_right.trans (hJ ▸ hU j))
    let h' : g ⁻¹ᵁ U i ⊓ g ⁻¹ᵁ U j ≤ g ⁻¹ᵁ (O false ⊓ O true) :=
      le_inf (inf_le_left.trans (g.preimage_mono (hI ▸ hU i)))
        (inf_le_right.trans (g.preimage_mono (hJ ▸ hU j)))
    change -(g.appLE A B hAB (actualPoleRestrict (le_inf hi hj) (actualPoleRestrict h a))) =
      -(actualPoleRestrict (le_inf hi' hj')
        (actualPoleRestrict h' (g.app (O false ⊓ O true) a)))
    exact congrArg Neg.neg (hCross h h')
  · rw [actualTwoOpenRefinementCocycle_apply_of_true_false _ _ _ _ _ _ _ _ hI hJ,
      actualTwoOpenRefinementCocycle_apply_of_true_false _ _ _ _ _ _ _ _ hI hJ]
    let h : U i ⊓ U j ≤ O false ⊓ O true :=
      le_inf (inf_le_right.trans (hJ ▸ hU j)) (inf_le_left.trans (hI ▸ hU i))
    let h' : g ⁻¹ᵁ U i ⊓ g ⁻¹ᵁ U j ≤ g ⁻¹ᵁ (O false ⊓ O true) :=
      le_inf (inf_le_right.trans (g.preimage_mono (hJ ▸ hU j)))
        (inf_le_left.trans (g.preimage_mono (hI ▸ hU i)))
    change g.appLE A B hAB (actualPoleRestrict (le_inf hi hj) (actualPoleRestrict h a)) =
      actualPoleRestrict (le_inf hi' hj')
        (actualPoleRestrict h' (g.app (O false ⊓ O true) a))
    exact hCross h h'
  · rw [actualTwoOpenRefinementCocycle_apply_of_same _ _ _ _ _ _ _ _ (hI.trans hJ.symm),
      actualTwoOpenRefinementCocycle_apply_of_same _ _ _ _ _ _ _ _ (hI.trans hJ.symm)]
    simp only [map_zero]

end WP.AlgebraicGeometry.MarkedCurves
