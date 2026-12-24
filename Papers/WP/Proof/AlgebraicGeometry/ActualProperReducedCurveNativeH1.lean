import Papers.WP.Proof.AlgebraicGeometry.ActualProperIntegralCurveNativeH1Graph
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedUnionNativeH1Finite
import Papers.WP.Proof.AlgebraicGeometry.ActualOtherComponentCount
import Papers.WP.Proof.AlgebraicGeometry.ActualProperCurveFiniteAttachment

/-! The native first structure cohomology of the original proper reduced
curve is finite over its original field, including reducible curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.ProjectiveH1
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ComponentStability
open WP.Geometry.Prestable Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves

private theorem actualProperZeroDimensional_nativeH1_finite {K : Type} [Field K]
    {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hDim : topologicalKrullDim X ≤ 0) : Module.Finite K (nativeStructureCohomology q 1) := by
  let : IsFinite q := actualProperZeroDimensional_isFinite q hDim
  let j := affinePoint K 0
  have hj : j ≫ lineStructureMorphism K = 𝟙 _ :=
    WP.Geometry.ProjectiveLineSections.affineZero_ground K
  let : IsClosedImmersion j := isClosedImmersion_of_comp_eq_id (lineStructureMorphism K) j hj
  let f := q ≫ j
  let : IsFinite f := inferInstanceAs (IsFinite (q ≫ j))
  let O := SheafOfModules.unit X.ringCatSheaf
  let E : SheafOfModules.free (R := X.ringCatSheaf) PUnit ≅ O :=
    coproductUniqueIso (fun _ : PUnit ↦ O)
  let : O.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso E inferInstance
  let V (_ : PUnit) : X.Opens := ⊤
  have hV : iSup V = ⊤ := by simp [V]
  have hFin :=
    actualFiniteProjectiveLine_framedModule_nativeH1_finite f O V (fun _ => Iso.refl _) hV
  have hq : f ≫ lineStructureMorphism K = q := by simp [f, Category.assoc, hj]
  exact hq ▸ hFin

private theorem dimension_one_of_not_zero {X : Scheme.{0}}
    (hDim : topologicalKrullDim X ≤ 1) (hZero : ¬topologicalKrullDim X ≤ 0) :
    topologicalKrullDim X = 1 := by
  apply hDim.antisymm
  by_contra! h
  exact hZero (Order.le_of_lt_succ h)

private theorem actualProperIntegralCurve_dimLeOne_nativeH1_finite {K : Type} [Field K]
    {X : Scheme.{0}} [IsIntegral X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hDim : topologicalKrullDim X ≤ 1) : Module.Finite K (nativeStructureCohomology q 1) := by
  by_cases h : topologicalKrullDim X ≤ 0
  · exact actualProperZeroDimensional_nativeH1_finite q h
  exact actualProperIntegralCurve_nativeH1_finite q (dimension_one_of_not_zero hDim h)

set_option maxHeartbeats 1700000 in
-- Descend the number of actual components and compare both original closed pieces.
private theorem actualProperReducedCurve_nativeH1_finite_aux (K : Type) [Field K] (n : ℕ) :
    ∀ {X : Scheme.{0}} [IsReduced X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q],
      topologicalKrullDim X ≤ 1 → Nat.card (IrreducibleComponent X) = n →
        Module.Finite K (nativeStructureCohomology q 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X _ q _ hDim hCard
    by_cases hEmpty : Nonempty ↥X
    · let : Nonempty ↥X := hEmpty
      let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
      let : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace q
      let : IsNoetherian X := ⟨⟩
      let : X.IsSeparated := ⟨by rw [← terminal.comp_from q]; infer_instance⟩
      let x : X := Classical.choice hEmpty
      let Z : IrreducibleComponent X := ⟨irreducibleComponent x,
        irreducibleComponent_mem_irreducibleComponents x⟩
      let Zc : Closeds X := ⟨Z.val, isClosed_of_mem_irreducibleComponents _ Z.property⟩
      let I := vanishingIdeal Zc
      let J := vanishingIdeal (otherComponentsClosed Z.val)
      let qI := I.subschemeι ≫ q
      let qJ := J.subschemeι ≫ q
      let : IsProper qI := inferInstanceAs (IsProper (I.subschemeι ≫ q))
      let : IsProper qJ := inferInstanceAs (IsProper (J.subschemeι ≫ q))
      let : IsReduced I.subscheme := vanishingIdeal_subscheme_isReduced Zc
      let : IsReduced J.subscheme :=
        vanishingIdeal_subscheme_isReduced (otherComponentsClosed Z.val)
      have hZ : Set.range I.subschemeι = Z.val := by
        rw [range_subschemeι]
        rfl
      let ei := I.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph
      have hIR : IsIrreducible (Set.range I.subschemeι) := hZ.symm ▸ Z.property.1
      let : IrreducibleSpace ↥I.subscheme :=
        ei.irreducibleSpace_iff.mpr (Subtype.irreducibleSpace hIR)
      let : IsIntegral I.subscheme := isIntegral_of_irreducibleSpace_of_isReduced _
      have hDimI : topologicalKrullDim I.subscheme ≤ 1 :=
        I.subschemeι.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hDim
      have hDimJ : topologicalKrullDim J.subscheme ≤ 1 :=
        J.subschemeι.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hDim
      let : Module.Finite K (nativeStructureCohomology qI 1) :=
        actualProperIntegralCurve_dimLeOne_nativeH1_finite qI hDimI
      have hLess := (actualOtherComponents_irreducibleComponent_card_lt Z).trans_eq hCard
      let : Module.Finite K (nativeStructureCohomology qJ 1) :=
        ih (Nat.card (IrreducibleComponent J.subscheme)) hLess qJ hDimJ rfl
      have hAttach := actualProperCurve_componentAttachment_isFinite q hDim I (hZ.symm ▸ Z.property)
      let : IsFinite ((I ⊔ J).subschemeι ≫ q) := by rwa [hZ] at hAttach
      have hUnion : Set.range I.subschemeι ∪ Set.range J.subschemeι = Set.univ := by
        rw [hZ, show Set.range J.subschemeι = otherComponentSet Z.val from range_otherComponentsι _,
          Set.eq_univ_iff_forall]
        intro y
        have hy : y ∈ ⋃₀ irreducibleComponents X := by rw [sUnion_irreducibleComponents]; trivial
        obtain ⟨W, hW, hyW⟩ := hy
        by_cases h : W = Z.val
        · exact Or.inl (h ▸ hyW)
        · exact Or.inr ⟨W, hW, h, hyW⟩
      have hIJ := closedUnion_ker_inf_eq_bot I.subschemeι J.subschemeι hUnion
      rw [ker_subschemeι, ker_subschemeι] at hIJ
      exact actualClosedUnion_nativeH1_finite q I J hIJ
    · let : IsEmpty ↥X := not_nonempty_iff.mp hEmpty
      exact actualProperZeroDimensional_nativeH1_finite q
        (topologicalKrullDim_zero_of_discreteTopology ↥X)

/-- Native first structure cohomology of an original proper reduced
field curve is finite, without assuming its arithmetic genus. -/
theorem actualProperReducedCurve_nativeH1_finite {K : Type} [Field K] {X : Scheme.{0}}
    [IsReduced X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
    (hDim : topologicalKrullDim X ≤ 1) : Module.Finite K (nativeStructureCohomology q 1) :=
  actualProperReducedCurve_nativeH1_finite_aux K (Nat.card (IrreducibleComponent X)) q hDim rfl

end WP.AlgebraicGeometry.MarkedCurves
