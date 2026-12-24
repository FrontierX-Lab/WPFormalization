import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadFibreGeneratedContraction
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionProjGeneratedImage

/-! The component contraction given by the original canonical comparison
lands in the actual closed scheme-theoretic image over the original base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.SectionConormal WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev p := F.prestable.projection
private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)
private abbrev r := ν F y e j ≫ q F y
private abbrev f := ν F y e j ≫ pullback.fst (p F) y

omit [IsAlgClosed K] [CharZero K] in
private theorem componentProjection_over : f F y e j ≫ p F = r F y e j ≫ y := by
  change (ν F y e j ≫ pullback.fst (p F) y) ≫ p F =
    (ν F y e j ≫ pullback.snd (p F) y) ≫ y
  calc
    _ = ν F y e j ≫ (pullback.fst (p F) y ≫ p F) := Category.assoc _ _ _
    _ = ν F y e j ≫ (pullback.snd (p F) y ≫ y) :=
      congrArg (ν F y e j ≫ ·) pullback.condition
    _ = _ := (Category.assoc _ _ _).symm

variable {ι : Type} (O : ι → F.prestable.curve.Opens)
    (A : ∀ i, (L F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))

private abbrev u (i k : ι) : Γ(F.prestable.curve, O i ⊓ O k) :=
  ↑(actualOpenFrameTransition O A i k)
private abbrev U := actualZariskiLineSectionProj_generatedOpen O (u F O A)
private abbrev G := actualAffineSectionRing_grade (p F) O (u F O A)
private abbrev hu (i k : ι) : IsUnit (u F O A i k) := (actualOpenFrameTransition O A i k).isUnit
private abbrev a := actualAffineSectionProj_generatedMap O (u F O A) (p F) (hu F O A)

private abbrev pImage := (a F O A).imageι ≫ gradedProjToCoefficients (G F O A)

set_option maxRecDepth 4300 in
set_option maxHeartbeats 4500000 in
-- Transport the original contraction point through its actual affine ground comparison.
/-- The normalized exceptional component maps to a unique rational point
of the actual kernel subscheme, preserving the original field test. -/
theorem actualForgetOnlyMarkBadFibre_generatedImage_contraction
    (hO : iSup O = ⊤)
    (hGenus : Module.finrank K (nativeStructureCohomology (r F y e j) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2)
    (hDomain : f F y e j ⁻¹ᵁ U F O A = ⊤) :
    ∃ (b : N F y e j ⟶ (U F O A).toScheme) (t : Spec (CommRingCat.of K) ⟶ Proj (G F O A)),
      b ≫ (U F O A).ι = f F y e j ∧ r F y e j ≫ t = b ≫ a F O A ∧
        ∃! z : Spec (CommRingCat.of K) ⟶ (a F O A).image,
          z ≫ (a F O A).imageι = t ∧ r F y e j ≫ z = b ≫ (a F O A).toImage ∧
            z ≫ (a F O A).imageι ≫ gradedProjToCoefficients (G F O A) = y := by
  obtain ⟨x, b, hx, hb, ⟨t, ht, _⟩⟩ :=
    actualForgetOnlyMarkBadFibre_generatedContraction F y e j O A hO hGenus hBranches hDomain
  let E := actualAffineSectionRing_groundProjIso (p F) O (u F O A)
  let t' := t ≫ E.inv
  have ht' : r F y e j ≫ t' = b ≫ a F O A := by
    change r F y e j ≫ t ≫ E.inv =
      b ≫ actualZariskiLineSectionProj_generatedMap O (u F O A) (hu F O A) ≫ E.inv
    rw [← Category.assoc, ← Category.assoc, ht]
  have hb' : b ≫ (U F O A).ι ≫ p F = r F y e j ≫ y := by
    rw [← Category.assoc, hb]
    exact componentProjection_over F y e j
  exact ⟨b, t', hb, ht', actualAffineSectionProj_generatedImage_uniqueContractedPoint
    (p F) O (u F O A) (hu F O A) (r F y e j) x hx y b hb' t' ht'⟩

omit [IsAlgClosed K] [CharZero K] in
/-- The actual image of the original generated canonical comparison is
proper over the base when its generated open is full and its Proj is locally of finite type. -/
theorem actualForgetOnlyMark_generatedImage_isProper
    [LocallyOfFiniteType (gradedProjToCoefficients (G F O A))] (hU : U F O A = ⊤) :
    IsProper ((a F O A).imageι ≫ gradedProjToCoefficients (G F O A)) := by
  let _ : IsProper (p F) := F.prestable.proper
  exact actualAffineSectionProj_generatedImage_isProper (p F) O (u F O A) (hu F O A) hU

set_option maxRecDepth 4300 in
set_option maxHeartbeats 3000000 in
-- The actual section-ring comparison and the closed image use different Proj presentations.
/-- The original normalized component maps to a unique rational point of
the actual geometric fibre of the scheme-theoretic image. -/
theorem actualForgetOnlyMarkBadFibre_generatedImageFibrePoint
    (hO : iSup O = ⊤)
    (hGenus : Module.finrank K (nativeStructureCohomology (r F y e j) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2)
    (hDomain : f F y e j ⁻¹ᵁ U F O A = ⊤) :
    ∃ b : N F y e j ⟶ (U F O A).toScheme, b ≫ (U F O A).ι = f F y e j ∧
      ∃! z : Spec (CommRingCat.of K) ⟶ pullback (pImage F O A) y,
        r F y e j ≫ z ≫ pullback.fst (pImage F O A) y = b ≫ (a F O A).toImage ∧
          z ≫ pullback.snd (pImage F O A) y = 𝟙 _ := by
  obtain ⟨x, b, hx, hb, t, ht, _⟩ :=
    actualForgetOnlyMarkBadFibre_generatedContraction F y e j O A hO hGenus hBranches hDomain
  let E := actualAffineSectionRing_groundProjIso F.prestable.projection O (u F O A)
  have ht' : r F y e j ≫ (t ≫ E.inv) = b ≫ a F O A := by
    change r F y e j ≫ t ≫ E.inv =
      b ≫ actualZariskiLineSectionProj_generatedMap O (u F O A) (hu F O A) ≫ E.inv
    simpa only [Category.assoc] using congrArg (· ≫ E.inv) ht
  have hBase : b ≫ (U F O A).ι ≫ F.prestable.projection = r F y e j ≫ y := by
    rw [← Category.assoc, hb]
    exact componentProjection_over F y e j
  obtain ⟨z₀, ⟨_, hz₀, hzBase⟩, _⟩ := actualAffineSectionProj_generatedImage_uniqueContractedPoint
    F.prestable.projection O (u F O A) (hu F O A) (r F y e j) x hx y b hBase
    (t ≫ E.inv) ht'
  have hCompat : z₀ ≫ pImage F O A = (𝟙 (Spec (CommRingCat.of K))) ≫ y := by
    simpa only [pImage, Category.id_comp] using hzBase
  let z := pullback.lift z₀ (𝟙 (Spec (CommRingCat.of K))) hCompat
  refine ⟨b, hb, z, ⟨?_, pullback.lift_snd _ _ _⟩, ?_⟩
  · rw [pullback.lift_fst]
    exact hz₀
  · intro w hw
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      have hComp : r F y e j ≫ w ≫ pullback.fst (pImage F O A) y = r F y e j ≫ z₀ :=
        hw.1.trans hz₀.symm
      have hComp' := congrArg (x ≫ ·) hComp
      simpa only [← Category.assoc, hx, Category.id_comp] using hComp'
    · rw [pullback.lift_snd]
      exact hw.2

end WP.AlgebraicGeometry.MarkedCurves
