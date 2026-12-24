import Papers.WP.Proof.AlgebraicGeometry.ActualAffineModuleNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualConductorCechEuler
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteReducedSectionEvaluation
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalConductorOrderedCechExact
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizedBranchCount
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationGroundSections
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationNativeH1
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedSpecialDivisorCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechNativeH0
import Papers.WP.Proof.AlgebraicGeometry.ActualProperReducedCurveNativeH1

/-! The normalized genus and the node count of the original proper nodal curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1
open WP.AlgebraicGeometry.ProjectiveH1 WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem finiteOfEquiv {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W] (e : V ≃ₗ[K] W) : Module.Finite K V :=
  Module.Finite.of_surjective e.symm.toLinearMap e.symm.surjective

private def homologyBinaryProductEquiv {K : Type} [Field K]
    (A B : CochainComplex (ModuleCat K) ℕ) (k : ℕ) :
    (A ⨯ B).homology k ≃ₗ[K] (A.homology k × B.homology k) := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat K) (ComplexShape.up ℕ) k
  exact (PreservesLimitPair.iso H A B ≪≫
    IsLimit.conePointUniqueUpToIso (limit.isLimit _)
      (ModuleCat.binaryProductLimitCone (A.homology k) (B.homology k)).isLimit).toLinearEquiv

private theorem affineNativeH1Subsingleton {K : Type} [Field K] {Y : Scheme.{0}} [IsAffine Y]
    (p : Y ⟶ Spec (CommRingCat.of K)) : Subsingleton (nativeStructureCohomology p 1) := by
  let O := SheafOfModules.unit Y.ringCatSheaf
  let E : SheafOfModules.free (R := Y.ringCatSheaf) PUnit ≅ O :=
    coproductUniqueIso (fun _ : PUnit => O)
  let : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent Y.ringCatSheaf).prop_of_iso E inferInstance
  exact actualAffineModule_nativeH1_zero O

private def finiteReducedNativeH0Equiv {K : Type} [Field K] [IsAlgClosed K] {Y : Scheme.{0}}
    [IsReduced Y] [Finite ↥Y] (p : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] :
    nativeStructureCohomology p 0 ≃ₗ[K] (Y → K) :=
  (actualGroundTopSectionsNativeH0Equiv p).symm.trans
    (actualFiniteReducedFieldScheme_globalSectionsLinearEquiv p)

private def normalizationNativeH0Equiv
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X]
    (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X) :
    nativeStructureCohomology ((actualGenericStalkCoproductMap X).fromNormalization ≫ q) 0 ≃ₗ[K]
      (Fin (n + 1) → K) := by
  let v := actualReducedCurveComponentNormalizationMap e
  let f := (actualGenericStalkCoproductMap X).fromNormalization
  let E := actualGenericStalkNormalization_componentsIso e q
  have hE : E.hom ≫ (v ≫ q) = f ≫ q := by
    rw [← Category.assoc, actualGenericStalkNormalization_componentsIso_over e q]
  exact (nativeStructureCohomologyIso (f ≫ q) (v ≫ q) E hE 0).symm.trans
    ((actualGroundTopSectionsNativeH0Equiv (v ≫ q)).symm.trans
      (actualNormalizationGroundSectionsEquiv q e))

set_option maxHeartbeats 4500000 in
-- The native Euler formula compares the five genuine degree-zero and degree-one spaces.
/-- The native first cohomology of an original connected proper nodal field
curve satisfies the genus formula using its actual normalized components
and its actual reduced singular scheme. -/
theorem actualNodalConductor_nativeGenusFormula
    {K : Type} [Field K] [CharZero K] [IsAlgClosed K] {X : Scheme.{0}}
    [IsReduced X] [IsNoetherian X]
    [ConnectedSpace ↥X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q] {n : ℕ}
    (e : Fin (n + 1) ≃ IrreducibleComponent X) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1) :
    Module.finrank K (nativeStructureCohomology q 1) + (n + 1) =
      (∑ j, Module.finrank K
        (nativeStructureCohomology (actualNormalizedComponentGround q e j) 1)) +
        Nat.card ↥(actualNodalSingularScheme q) + 1 := by
  let ν := (actualGenericStalkCoproductMap X).fromNormalization
  let i := actualNodalSingularι q
  let w := actualNodalNormalizedConductorMap q
  let D := actualNodalSingularScheme q
  let W := actualNodalNormalizedConductor q
  let : IsFinite ν := actualGenericStalkNormalization_isFinite q e
  let : IsFinite w := inferInstanceAs (IsFinite (pullback.fst ν i ≫ ν))
  let : IsReduced W := actualNodalNormalizedConductor_isReduced q hNodal
  let : Finite ↥D := actualNodalSingularScheme_finite q hNodal hDim
  let : Finite ↥W := actualNodalNormalizedConductor_finite q e hNodal hDim
  let : LocallyOfFiniteType (i ≫ q) := inferInstance
  let : LocallyOfFiniteType (w ≫ q) := inferInstance
  let : IsAffine D := actualFiniteReducedScheme_isAffine (i ≫ q)
  let : IsAffine W := actualFiniteReducedScheme_isAffine (w ≫ q)
  let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
  let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
  let A := X.affineCover.finiteSubcover
  let a := (Fintype.equivFin A.I₀).symm
  let U (j : Fin (Fintype.card A.I₀)) := (A.f (a j)).opensRange
  have hU : iSup U = ⊤ :=
    (a.surjective.iSup_comp (fun j => (A.f j).opensRange)).trans A.iSup_opensRange
  have hAff (j : Fin (Fintype.card A.I₀)) : IsAffineOpen (U j) := by
    let : IsAffine (A.X (a j)) := by dsimp [A]; infer_instance
    exact isAffineOpen_opensRange (A.f (a j))
  let S := actualNodalConductorOrderedCechShortComplex q e hNodal U hAff
  let hS := actualNodalConductorOrderedCech_shortExact q e hNodal U hAff
  let C₀ := (actualFiniteOrderedCechHomologyZeroEquivNativeStructure q U hU).trans
    (degreeZeroGroundEquiv q (actualProperConnectedReduced_groundConstants_bijective q))
  let C₁ := actualFiniteOrderedCechHomologyOneEquivNativeStructure q U hU hAff
  let N₀ := (actualFiniteOrderedCechPushforwardHomologyZeroEquivNativeStructure q U hU ν).trans
    (normalizationNativeH0Equiv q e)
  let N₁ := (actualFiniteOrderedCechPushforwardHomologyOneEquivNativeStructure ν q U hU hAff).trans
    (actualNormalizationNativeH1Equiv q e)
  let D₀ := (actualFiniteOrderedCechPushforwardHomologyZeroEquivNativeStructure q U hU i).trans
    (finiteReducedNativeH0Equiv (i ≫ q))
  let D₁ := actualFiniteOrderedCechPushforwardHomologyOneEquivNativeStructure i q U hU hAff
  let W₀ := (actualFiniteOrderedCechPushforwardHomologyZeroEquivNativeStructure q U hU w).trans
    (finiteReducedNativeH0Equiv (w ≫ q))
  let W₁ := actualFiniteOrderedCechPushforwardHomologyOneEquivNativeStructure w q U hU hAff
  let M₀ : S.X₂.homology 0 ≃ₗ[K] ((Fin (n + 1) → K) × (D → K)) :=
    (homologyBinaryProductEquiv _ _ 0).trans (N₀.prodCongr D₀)
  let M₁ : S.X₂.homology 1 ≃ₗ[K]
      ((∀ j, nativeStructureCohomology (actualNormalizedComponentGround q e j) 1) ×
        nativeStructureCohomology (i ≫ q) 1) :=
    (homologyBinaryProductEquiv _ _ 1).trans (N₁.prodCongr D₁)
  let : ∀ j, Module.Finite K
      (nativeStructureCohomology (actualNormalizedComponentGround q e j) 1) :=
    actualNormalizedComponent_nativeH1_finite q e hNodal
  let : Module.Finite K (nativeStructureCohomology q 1) :=
    actualProperReducedCurve_nativeH1_finite q hDim
  let : Subsingleton (nativeStructureCohomology (i ≫ q) 1) := affineNativeH1Subsingleton (i ≫ q)
  let : Module.Finite K (nativeStructureCohomology (i ≫ q) 1) :=
    Module.Finite.of_surjective (0 : K →ₗ[K] nativeStructureCohomology (i ≫ q) 1)
      (fun y => ⟨0, Subsingleton.elim _ _⟩)
  let : Module.Finite K (S.X₁.homology 0) := finiteOfEquiv C₀
  let : Module.Finite K (S.X₁.homology 1) := finiteOfEquiv C₁
  let : Module.Finite K (S.X₂.homology 0) := finiteOfEquiv M₀
  let : Module.Finite K (S.X₂.homology 1) := finiteOfEquiv M₁
  let : Module.Finite K (S.X₃.homology 0) := finiteOfEquiv W₀
  let : Subsingleton (nativeStructureCohomology (w ≫ q) 1) := affineNativeH1Subsingleton (w ≫ q)
  have euler := actualConductorCechEuler S hS (W₁.injective.subsingleton)
  let : Fintype D := Fintype.ofFinite D
  let : Fintype W := Fintype.ofFinite W
  have hC₀ : Module.finrank K (S.X₁.homology 0) = 1 :=
    C₀.finrank_eq.trans (Module.finrank_self K)
  have hC₁ : Module.finrank K (S.X₁.homology 1) =
      Module.finrank K (nativeStructureCohomology q 1) := C₁.finrank_eq
  have hM₀ : Module.finrank K (S.X₂.homology 0) = (n + 1) + Nat.card ↥D := by
    simp only [M₀.finrank_eq, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin, Nat.card_eq_fintype_card]
  let : ∀ j, Module.Free K (nativeStructureCohomology (actualNormalizedComponentGround q e j) 1) :=
    fun j => Module.Free.of_divisionRing K (nativeStructureCohomology
      (actualNormalizedComponentGround q e j) 1)
  let : Module.Free K (∀ j, nativeStructureCohomology (actualNormalizedComponentGround q e j) 1) :=
    Module.Free.of_divisionRing K _
  have hM₁ : Module.finrank K (S.X₂.homology 1) =
      (∑ j, Module.finrank K
        (nativeStructureCohomology (actualNormalizedComponentGround q e j) 1)) := by
    rw [M₁.finrank_eq, Module.finrank_prod, Module.finrank_pi_fintype,
      Module.finrank_zero_of_subsingleton (R := K) (M := nativeStructureCohomology (i ≫ q) 1),
      add_zero]
  have hW₀ : Module.finrank K (S.X₃.homology 0) = Nat.card ↥W :=
    W₀.finrank_eq.trans
      ((Module.finrank_fintype_fun_eq_card (R := K) (η := W)).trans Nat.card_eq_fintype_card.symm)
  have hBranches : Nat.card ↥W = 2 * Nat.card ↥D :=
    actualNodalNormalizedConductor_card_eq_twice_singular q e hNodal hDim
  rw [hC₀, hW₀, hM₁, hM₀, hC₁, hBranches] at euler
  change Module.finrank K (nativeStructureCohomology q 1) + (n + 1) =
    (∑ j, Module.finrank K (nativeStructureCohomology (actualNormalizedComponentGround q e j) 1)) +
      Nat.card ↥D + 1
  omega

end WP.AlgebraicGeometry.MarkedCurves
