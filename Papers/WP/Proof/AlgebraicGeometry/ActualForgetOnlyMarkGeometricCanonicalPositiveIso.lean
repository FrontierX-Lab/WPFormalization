import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkGeometricCanonicalPositiveCover
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneSectionProjFlatBaseChange

/-! Positive unmarked canonical degree on every component gives the actual
original geometric fibre isomorphism. -/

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

variable {m : ℕ} (O : Fin m → F.prestable.curve.Opens)
    (A : ∀ i, (actualStableCanonicalModuleLine_arbitraryBase F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))

private abbrev V (i : Fin m) := t F y ⁻¹ᵁ O i
private abbrev u := actualZariskiGluedLine_restrictTransition O
  (fun i j => (actualOpenFrameTransition O A i j).val) (t F y)
private abbrev G := actualZariskiLineSectionRing_grade (V F y O) (u F y O A)
private abbrev p :=
  gradedProjToCoefficients (G F y O A) ≫ Spec.map (affineGroundConstantsTop (q F y))
private abbrev unit (i k : Fin m) : IsUnit (u F y O A i k) :=
  (actualOpenFrameTransition O A i k).isUnit.map ((t F y).app (O i ⊓ O k)).hom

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
  let _ : IsProper (q F y) := (Q F y).proper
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

set_option maxRecDepth 4500 in
set_option maxHeartbeats 5100000 in
-- Use the same original affine charts and the same coefficient projection.
/-- If every normalized component has positive degree, the actual geometric section
Proj is isomorphic over the original field to the original geometric fibre. -/
theorem actualForgetOnlyMarkGeometricCanonical_iso_of_positiveDegrees
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hDegree :
      letI : IsReduced (X F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (X F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (Q F y).proper
      ∀ k, degreePositive F y e k) :
    ∃ E : X F y ≅ Proj (G F y O A), E.hom ≫ p F y O A = q F y := by
  let _ : IsProper (q F y) := (Q F y).proper
  obtain ⟨h₀, h₁⟩ := pullbackFrames_affine F y O hAff
  have hCover :=
    actualForgetOnlyMarkFibre_hasAffinePositiveCover_of_positiveDegree F y O A e hO hAff hDegree
  have hGen : actualZariskiLineSectionProj_hasPositiveCover (V F y O) (u F y O A) := by
    intro x
    obtain ⟨d, hd, s, hx, _⟩ := hCover x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨d, hd, s, i, hi⟩
  have hSub : ∀ x : X F y, ∃ (d : ℕ) (_ : 0 < d)
      (s : actualZariskiLinePowerSections (V F y O) (u F y O A) d),
      let S := actualZariskiLinePowerSections_nonvanishing (V F y O) (u F y O A) s
      IsAffineOpen S ∧ x ∈ S := by
    intro x
    obtain ⟨d, hd, s, hx, hs⟩ := hCover x
    exact ⟨d, hd, s, hs, hx⟩
  let a := actualZariskiLineSectionProj_comparison (V F y O) (u F y O A) (unit F y O A) hGen
  let _ : IsIso a := actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover
    (V F y O) (u F y O A) h₀ h₁ (unit F y O A) (q F y) hSub
  have ha : a ≫ p F y O A = q F y := by
    change actualZariskiLineSectionProj_comparison (V F y O) (u F y O A) (unit F y O A) hGen ≫
      gradedProjToCoefficients (G F y O A) ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (q F y).appTop) = q F y
    rw [← Category.assoc, actualZariskiLineSectionProj_comparison_over, Spec.map_comp,
      ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  exact ⟨asIso a, ha⟩

/-- In the positive-degree case the coefficient-relative Proj itself is the
original geometric fibre, over the actual coefficient field. -/
theorem actualForgetOnlyMarkGeometricAffineCanonical_iso_of_positiveDegrees
    (hO : iSup O = ⊤) (hAff : ∀ i, IsAffineOpen (O i))
    (hDegree :
      letI : IsReduced (X F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (X F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (Q F y).proper
      ∀ k, degreePositive F y e k) :
    let G' := actualAffineSectionRing_grade (q F y) (V F y O) (u F y O A)
    ∃ E : X F y ≅ Proj G', E.hom ≫ gradedProjToCoefficients G' = q F y := by
  obtain ⟨E, hE⟩ := actualForgetOnlyMarkGeometricCanonical_iso_of_positiveDegrees
    F y O A e hO hAff hDegree
  let J := actualAffineSectionRing_groundProjIso (q F y) (V F y O) (u F y O A)
  have hJ : J.hom ≫ p F y O A = _ :=
    actualAffineSectionRing_groundProjIso_toBase (q F y) (V F y O) (u F y O A)
  refine ⟨E ≪≫ J.symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [← hJ, Iso.inv_hom_id_assoc, hE]

end WP.AlgebraicGeometry.MarkedCurves
