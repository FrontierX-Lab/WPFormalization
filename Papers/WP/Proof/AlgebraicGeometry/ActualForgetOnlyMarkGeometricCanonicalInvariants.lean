import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricExceptionalInvariants
import Papers.WP.Proof.AlgebraicGeometry.ActualUnmarkedStabilityComparisonOfCurveIso
import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalPositiveIso
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedDensity

/-! Genus and normalized stability of the canonical model on geometric fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev J := cartesianStableFamily F y
private abbrev X := (J F y).prestable.curve
private abbrev q := (J F y).prestable.projection
private abbrev t := pullback.fst F.prestable.projection y
private abbrev Q := F.prestable.geometricFibres K y
private abbrev mark := (J F y).prestable.marks

variable {m : ℕ} (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))

private abbrev V (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev W := actualZariskiLineSectionProj_generatedOpen (V F y O) (u F y O A)
private abbrev G := actualZariskiLineSectionRing_grade (V F y O) (u F y O A)
private abbrev Y := Proj (G F y O A)
private abbrev p :=
  gradedProjToCoefficients (G F y O A) ≫ Spec.map (affineGroundConstantsTop (q F y))
private abbrev unit (i k : Fin m) : IsUnit (u F y O A i k) :=
  (actualOpenFrameTransition O A i k).isUnit.map ((t F y).app (O i ⊓ O k)).hom
private abbrev c := actualZariskiLineSectionProj_generatedMap
  (V F y O) (u F y O A) (unit F y O A)

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (X F y))

private abbrev r (k : Fin (n + 1)) :=
  (actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e k)) ≫
    actualReducedCurveComponentι (e k)) ≫ q F y
private abbrev s₀ : Fin 0 → (Spec (CommRingCat.of K) ⟶ X F y) := Fin.elim0

private abbrev degreePositive
    [IsReduced (X F y)] [IsNoetherian (X F y)] [IsProper (q F y)] (k : Fin (n + 1)) :=
  2 < 2 * Module.finrank K (nativeStructureCohomology (r F y e k) 1) +
    Nat.card (originalNormalizedSpecialPoints (q F y) e (s₀ F y) k)

omit [IsAlgClosed K] [CharZero K] in
private theorem pullbackFrames_affine (hAff : ∀ i, IsAffineOpen (O i)) :
    (∀ i, IsAffineOpen (⊤ ⊓ V F y O i)) ∧
      (∀ i k, IsAffineOpen (⊤ ⊓ (V F y O i ⊓ V F y O k))) := by
  let _ : IsProper (q F y) := (J F y).prestable.proper
  let _ : IsAffineHom (t F y) :=
    MorphismProperty.pullback_fst _ _ (inferInstance : IsAffineHom y)
  have hV (i : Fin m) : IsAffineOpen (V F y O i) := (hAff i).preimage (t F y)
  refine ⟨fun i => ?_, fun i k => ?_⟩
  · simpa only [top_inf_eq] using hV i
  · let _ : IsSeparated (terminal.from (X F y)) := by
      rw [← terminal.comp_from (q F y)]
      infer_instance
    let hDiagonal : IsAffineHom (pullback.diagonal (terminal.from (X F y))) := inferInstance
    simpa only [top_inf_eq] using @IsAffineOpen.inf (X F y) hDiagonal _ _ (hV i) (hV k)

/-- Enumerate the irreducible components of the actual target, including the
case in which it has only a single component. -/
private theorem targetComponents (T : Scheme.{0}) [IsNoetherian T] [ConnectedSpace ↥T] :
    ∃ d : ℕ, Nonempty (Fin (d + 1) ≃ IrreducibleComponent T) := by
  classical
  let I := IrreducibleComponent T
  let : Finite I := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  let : Fintype I := Fintype.ofFinite I
  let x : T := Classical.choice inferInstance
  have hNonempty : Nonempty I := by
    obtain ⟨z, hz, _⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      {x} isIrreducible_singleton
    exact ⟨⟨z, hz⟩⟩
  let : Nonempty I := hNonempty
  let d := Fintype.card I - 1
  have hd : d + 1 = Fintype.card I := by
    have hc : 0 < Fintype.card I := Fintype.card_pos
    dsimp only [d]
    omega
  exact ⟨d, ⟨(finCongr hd).trans (Fintype.equivFin I).symm⟩⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 7600000 in
-- Compare the image map with the section Proj on all members of the chosen cover.
/-- The absolute comparison is defined everywhere and is surjective over the ground field. -/
private theorem comparison
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g) :
    W F y O A = ⊤ ∧ ∃ b : X F y ⟶ Y F y O A, Surjective b ∧
      (W F y O A).ι ≫ b = c F y O A ∧ b ≫ p F y O A = q F y := by
  let _ : IsProper (q F y) := (Q F y).proper
  obtain ⟨h₀, h₁⟩ := pullbackFrames_affine F y O hAff
  have hW : W F y O A = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨d, hd, s, i, hi⟩ := actualForgetOnlyMarkFibre_hasPositiveCover F y O A hO hAff hRange x
    exact le_iSup (fun a :
      (Σ k : ℕ, {v : actualZariskiLinePowerSections (V F y O) (u F y O A) k // 0 < k}) ×
        Fin m => actualZariskiLinePowerSections_chartOpen (V F y O) (u F y O A) a.1.2.val a.2)
      ⟨⟨d, ⟨s, hd⟩⟩, i⟩ hi
  let E := actualAffineSectionRing_groundProjIso (q F y) (V F y O) (u F y O A)
  let a := actualAffineSectionProj_generatedMap (V F y O) (u F y O A) (q F y) (unit F y O A)
  let _ : Surjective a :=
    (actualAffineSectionProj_generatedMap_proper_surjective (V F y O) (u F y O A) h₀ h₁
      (unit F y O A) (q F y) hW).2.1
  let _ : Surjective (c F y O A) := by
    have h : c F y O A = a ≫ E.hom := by
      change c F y O A = (c F y O A ≫ E.inv) ≫ E.hom
      rw [Category.assoc, E.inv_hom_id, Category.comp_id]
    rw [h]
    infer_instance
  let _ : IsIso (W F y O A).ι := by
    rw [hW, ← Scheme.topIso_hom]
    infer_instance
  have hc : c F y O A ≫ p F y O A = (W F y O A).ι ≫ q F y := by
    have hE : E.hom ≫ p F y O A =
        gradedProjToCoefficients (actualAffineSectionRing_grade (q F y) (V F y O) (u F y O A)) :=
      actualAffineSectionRing_groundProjIso_toBase (q F y) (V F y O) (u F y O A)
    have h' : a ≫ E.hom = c F y O A := by
      change (c F y O A ≫ E.inv) ≫ E.hom = _
      rw [Category.assoc, E.inv_hom_id, Category.comp_id]
    rw [← h', Category.assoc, hE]
    exact actualAffineSectionProj_generatedMap_over (V F y O) (u F y O A) (q F y) (unit F y O A)
  refine ⟨hW, inv (W F y O A).ι ≫ c F y O A, inferInstance, ?_, ?_⟩
  · rw [IsIso.hom_inv_id_assoc]
  · rw [Category.assoc, hc, IsIso.inv_hom_id_assoc]

set_option maxRecDepth 5200 in
set_option maxHeartbeats 9400000 in
-- The branch comparison uses both the positive system and exceptional contraction.
/-- A positive canonical system gives an isomorphism. Otherwise the unique marked
rational bridge contracts to an ordinary node. Both cases give the same genus and
the comparison for every normalized component on the target. -/
theorem actualForgetOnlyMarkGeometricCanonical_invariants
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i)) (hRange : 2 < 2 * g)
    [IsProper (p F y O A)] [IsNoetherian (Y F y O A)] [IsReduced (Y F y O A)]
    [ConnectedSpace ↥(Y F y O A)] (hDim : topologicalKrullDim (Y F y O A) ≤ 1) :
    letI : IsReduced (X F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
    letI : AlgebraicGeometry.IsNoetherian (X F y) :=
      actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
    letI : IsProper (q F y) := (Q F y).proper
    AtWorstNodal (p F y O A) ∧ Module.finrank K (nativeStructureCohomology (p F y O A) 1) = g ∧
      ∃ l : ℕ, ∃ e' : Fin (l + 1) ≃ IrreducibleComponent (Y F y O A),
        ActualUnmarkedNormalizedStabilityComparison (q F y) (p F y O A) e e' := by
  classical
  let _ : IsReduced (X F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : AlgebraicGeometry.IsNoetherian (X F y) :=
    actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let _ : IsProper (q F y) := (Q F y).proper
  let _ : ConnectedSpace (X F y) :=
    actualPointedPrestableGeometricFibre_connectedSpace F.prestable y
  let _ : Finite (MarkedFamilyIso (q F y) (q F y) (mark F y) (mark F y)) := F.stable K y
  by_cases hPos : ∀ k, degreePositive F y e k
  · obtain ⟨E, hE⟩ := actualForgetOnlyMarkGeometricCanonical_iso_of_positiveDegrees
      F y O A e hO hAff hPos
    obtain ⟨l, ⟨f⟩⟩ := targetComponents (Y F y O A)
    obtain ⟨hN, hR, hC⟩ := actualUnmarkedStabilityComparison_of_curveIso
      (q F y) (p F y O A) e f E hE (Q F y).nodal (Q F y).dimension.le hDim hPos
    exact ⟨hN, hR.trans (Q F y).genus, l, f, hC⟩
  rw [not_forall] at hPos
  obtain ⟨j, hj⟩ := hPos
  let x := (mark F y) 0 (IsLocalRing.closedPoint K)
  let D : IrreducibleComponent (X F y) :=
    ⟨irreducibleComponent x, irreducibleComponent_mem_irreducibleComponents x⟩
  have hx : x ∈ D.val := mem_irreducibleComponent
  have hSmooth := (actualStableFieldMark_lift_on_normalizedComponent (J F y) 0 D hx).2
  have h := actualOneMark_normalizedCanonicalDegree_or_twoBranchesWithMark (q F y) e j (mark F y)
    (J F y).prestable.section_eq (Q F y).nodal (Q F y).dimension.le hSmooth hRange (Q F y).genus
  have hAlt : degreePositive F y e j ∨
      (Module.finrank K (nativeStructureCohomology (r F y e j) 1) = 0 ∧
        Nat.card (originalNormalizedSpecialPoints (q F y) e (s₀ F y) j) = 2 ∧
        (mark F y) 0 (IsLocalRing.closedPoint K) ∈ (e j).val) := by
    let d := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
      actualReducedCurveComponentι (e j) ≫ q F y
    have hd : r F y e j = d := Category.assoc _ _ _
    unfold degreePositive
    rw [hd]
    exact h
  obtain ⟨hg, hb', hm⟩ := hAlt.resolve_left hj
  obtain ⟨hW, b, hSurj, hb, hOver⟩ := comparison F y O A hO hAff hRange
  let _ : Surjective b := hSurj
  exact actualForgetOnlyMarkGeometricExceptional_invariants
    F y O A e j hO hAff hRange hg hb' hm hW b hb hOver hDim

end WP.AlgebraicGeometry.MarkedCurves
