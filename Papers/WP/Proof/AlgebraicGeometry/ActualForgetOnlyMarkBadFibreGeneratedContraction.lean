import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadCanonicalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualTrivialLinePowerNonvanishing
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjGeneratedOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionConstantAffineFactorization

/-! The actual comparison defined by all original canonical sections
contracts a destabilizing normalized component when defined there. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.CurveGenus WP.Geometry.Prestable
open WP.Geometry.SectionConormal WP.Geometry.GroundSections WP.Geometry.ProjectiveLineSections
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K : Type} [CommRing R] [Field K] [IsAlgClosed K] [CharZero K] {g : ℕ}
    (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g 1)
    (y : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of R))

private abbrev C := (cartesianStableFamily F y).prestable.curve
private abbrev q := (cartesianStableFamily F y).prestable.projection
private abbrev L := actualStableCanonicalModuleLine_arbitraryBase F

variable {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent (C F y)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev ν := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
    actualReducedCurveComponentι (e j)
private abbrev r := ν F y e j ≫ q F y
private abbrev f := ν F y e j ≫ pullback.fst F.prestable.projection y

variable {ι : Type} (O : ι → F.prestable.curve.Opens)
    (A : ∀ i, (L F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))

private abbrev u (i k : ι) : Γ(F.prestable.curve, O i ⊓ O k) :=
  ↑(actualOpenFrameTransition O A i k)
private abbrev U := actualZariskiLineSectionProj_generatedOpen O (u F O A)
private abbrev G := actualZariskiLineSectionRing_grade O (u F O A)
private abbrev a := actualZariskiLineSectionProj_generatedMap O (u F O A)
  (fun i k => (actualOpenFrameTransition O A i k).isUnit)

set_option maxRecDepth 4300 in
set_option maxHeartbeats 4500000 in
-- Use the chosen original section's chart, whose preimage contains the whole normalized component.
/-- If the actual generated locus contains the destabilizing normalized
component, its own canonical comparison sends that component to a unique
rational point. The comparison is the glued map from the original sections. -/
theorem actualForgetOnlyMarkBadFibre_generatedContraction
    (hO : iSup O = ⊤)
    (hGenus : Module.finrank K (nativeStructureCohomology (r F y e j) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2)
    (hDomain : f F y e j ⁻¹ᵁ U F O A = ⊤) :
    ∃ (x : Spec (CommRingCat.of K) ⟶ N F y e j) (b : N F y e j ⟶ (U F O A).toScheme),
      x ≫ r F y e j = 𝟙 _ ∧ b ≫ (U F O A).ι = f F y e j ∧
        ∃! t : Spec (CommRingCat.of K) ⟶ Proj (G F O A), r F y e j ≫ t = b ≫ a F O A := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let T := F.prestable.geometricFibres K y
  let _ : IsProper (q F y) := T.proper
  obtain ⟨E, hE, _⟩ := exists_actualNormalizedTwoBranchProjectiveLine
    (q F y) e j T.nodal T.dimension.le hGenus hBranches
  have hEr : E.hom ≫ lineStructureMorphism K = r F y e j := hE
  have hC := constants_bijective_of_iso E (r F y e j) (lineStructureMorphism K) hEr
    (constants_bijective K)
  let x := affinePoint K 0 ≫ E.inv
  have hx : x ≫ r F y e j = 𝟙 _ := by
    change (affinePoint K 0 ≫ E.inv) ≫ r F y e j = _
    rw [Category.assoc, ← hEr, E.inv_hom_id_assoc]
    exact affineZero_ground K
  have hConst : ∀ c : Γ(N F y e j, ⊤), c = 0 ∨ IsUnit c := by
    intro c
    obtain ⟨k, rfl⟩ := hC.surjective c
    by_cases h : k = 0
    · left
      rw [h, map_zero]
    · exact Or.inr ((isUnit_iff_ne_zero.mpr h).map (constants (r F y e j)).hom)
  have hRange : Set.range (f F y e j) ⊆ Set.range (U F O A).ι := by
    rintro _ ⟨z, rfl⟩
    have hz : z ∈ f F y e j ⁻¹ᵁ U F O A := hDomain.symm ▸ Opens.mem_top z
    exact ⟨⟨f F y e j z, hz⟩, rfl⟩
  let b := IsOpenImmersion.lift (U F O A).ι (f F y e j) hRange
  have hb : b ≫ (U F O A).ι = f F y e j := IsOpenImmersion.lift_fac _ _ _
  let z := x (IsLocalRing.closedPoint K)
  have hz : z ∈ f F y e j ⁻¹ᵁ U F O A := hDomain.symm ▸ Opens.mem_top z
  rw [U, actualZariskiLineSectionProj_preimage_generatedOpen] at hz
  obtain ⟨d, hz⟩ := Opens.mem_iSup.mp hz
  obtain ⟨hd, hz⟩ := Opens.mem_iSup.mp hz
  obtain ⟨s, hz⟩ := Opens.mem_iSup.mp hz
  let v := actualNormalizationComponentι (q F y) e j ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization
  have hv : v = ν F y e j := actualNormalizationComponentι_comp_normalization (q F y) e j
  have hUnit : (Scheme.Modules.pullback (f F y e j)).obj (L F) ≅ unit (N F y e j) := by
    change (Scheme.Modules.pullback (ν F y e j ≫ pullback.fst F.prestable.projection y)).obj
      (L F) ≅ unit (N F y e j)
    rw [← hv]
    exact actualForgetOnlyMarkBadCanonicalFibre_unitIso F y e j hGenus hBranches
  have hS := actualTrivialPullbackLinePower_nonvanishing_top_or_bot
    O A (f F y e j) hO hUnit hConst s
  have hTop : f F y e j ⁻¹ᵁ actualZariskiLinePowerSections_nonvanishing O (u F O A) s = ⊤ :=
    hS.resolve_right fun h => by rw [h] at hz; exact hz
  let t := actualZariskiLineSectionRing_gradeInclusion O (u F O A) d s
  have ht : t ∈ G F O A d := ⟨s, rfl⟩
  let W : (Proj (G F O A)).affineOpens :=
    ⟨Proj.basicOpen (G F O A) t, Proj.isAffineOpen_basicOpen (G F O A) t ht hd⟩
  have hW : (b ≫ a F O A) ⁻¹ᵁ W.val = ⊤ := by
    change (b ≫ a F O A) ⁻¹ᵁ Proj.basicOpen (G F O A) t = ⊤
    rw [Scheme.Hom.comp_preimage, a, actualZariskiLineSectionProj_generatedMap_preimage O
      (u F O A) s hd, ← Scheme.Hom.comp_preimage, hb, hTop]
  have hImage : Set.range (b ≫ a F O A) ⊆ (W.val : Set (Proj (G F O A))) := by
    rintro _ ⟨w, rfl⟩
    change w ∈ (b ≫ a F O A) ⁻¹ᵁ W.val
    rw [hW]
    exact Opens.mem_top w
  exact ⟨x, b, hx, hb, existsUnique_actualConstantMap_of_affineChart (r F y e j) x hx hC.surjective
    (b ≫ a F O A) W hImage⟩

end WP.AlgebraicGeometry.MarkedCurves
