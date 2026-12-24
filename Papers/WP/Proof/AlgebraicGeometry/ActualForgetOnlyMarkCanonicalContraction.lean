import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkBadCanonicalFibre
import Papers.WP.Proof.AlgebraicGeometry.ActualPointedPrestableGeometricFibreStructure
import Papers.WP.Proof.AlgebraicGeometry.ActualSectionConstantAffineFactorization
import Papers.WP.Proof.AlgebraicGeometry.ActualTrivialLinePowerNonvanishing

/-! Canonical maps contract the original destabilizing component to a unique rational point. -/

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

variable {ι J : Type} (O : ι → F.prestable.curve.Opens)
    (A : ∀ i, (L F).over (O i) ≅
      SheafOfModules.unit (F.prestable.curve.ringCatSheaf.over (O i)))

private abbrev u (i k : ι) : Γ(F.prestable.curve, O i ⊓ O k) :=
  ↑(actualOpenFrameTransition O A i k)

set_option maxRecDepth 4100 in
set_option maxHeartbeats 3600000 in
-- Use only the actual canonical chart pullbacks and the same normalized component.
/-- A map defined by original canonical powers collapses a normalized rational
two-branch component to a unique rational point of the actual target. -/
theorem actualForgetOnlyMarkCanonicalMap_contractsTwoBranchComponent
    (hO : iSup O = ⊤) {d : ℕ}
    (s : J → actualZariskiLinePowerSections O (u F O A) d)
    {Z : Scheme.{0}} (a : C F y ⟶ Z) (W : J → Z.affineOpens)
    (hCover : (⨆ k, a ⁻¹ᵁ (W k).val) = ⊤)
    (hCharts : ∀ k, a ⁻¹ᵁ (W k).val = pullback.fst F.prestable.projection y ⁻¹ᵁ
      actualZariskiLinePowerSections_nonvanishing O (u F O A) (s k))
    (hGenus : Module.finrank K (nativeStructureCohomology (r F y e j) 1) = 0)
    (hBranches :
      letI : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
      letI : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
      letI : IsProper (q F y) := (F.prestable.geometricFibres K y).proper
      Nat.card (originalNormalizedSpecialPoints (q F y) e
        (Fin.elim0 : Fin 0 → (Spec (CommRingCat.of K) ⟶ C F y)) j) = 2) :
    ∃! t : Spec (CommRingCat.of K) ⟶ Z, r F y e j ≫ t = ν F y e j ≫ a := by
  let _ : IsReduced (C F y) := actualPointedPrestableGeometricFibre_isReduced F.prestable y
  let _ : IsNoetherian (C F y) := actualPointedPrestableGeometricFibre_isNoetherian F.prestable y
  let T := F.prestable.geometricFibres K y
  let _ : IsProper (q F y) := T.proper
  let v := actualNormalizationComponentι (q F y) e j ≫
    (actualGenericStalkCoproductMap (C F y)).fromNormalization
  have hv : v = ν F y e j := actualNormalizationComponentι_comp_normalization (q F y) e j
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
  have hConst : ∀ b : Γ(N F y e j, ⊤), b = 0 ∨ IsUnit b := by
    intro b
    obtain ⟨c, rfl⟩ := hC.surjective b
    by_cases h : c = 0
    · left
      rw [h, map_zero]
    · exact Or.inr ((isUnit_iff_ne_zero.mpr h).map (constants (r F y e j)).hom)
  let b := v ≫ a
  let k (i : J) := b ⁻¹ᵁ (W i).val
  have hTop : iSup k = ⊤ := by
    change (⨆ i, (v ≫ a) ⁻¹ᵁ (W i).val) = ⊤
    simp only [Scheme.Hom.comp_preimage]
    exact v.iSup_preimage_eq_top hCover
  let z := x (IsLocalRing.closedPoint K)
  have hz : z ∈ iSup k := by
    rw [hTop]
    exact Set.mem_univ _
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz
  have hK : k i = ⊤ ∨ k i = ⊥ := by
    change (v ≫ a) ⁻¹ᵁ (W i).val = ⊤ ∨ (v ≫ a) ⁻¹ᵁ (W i).val = ⊥
    rw [Scheme.Hom.comp_preimage, hCharts, ← Scheme.Hom.comp_preimage]
    exact actualTrivialPullbackLinePower_nonvanishing_top_or_bot O A
      (v ≫ pullback.fst F.prestable.projection y) hO
      (actualForgetOnlyMarkBadCanonicalFibre_unitIso F y e j hGenus hBranches) hConst (s i)
  have hiTop : k i = ⊤ := hK.resolve_right fun h => by
    rw [h] at hi
    exact hi
  have hW : Set.range b ⊆ ((W i).val : Set Z) := by
    rintro _ ⟨p, rfl⟩
    change p ∈ k i
    rw [hiTop]
    exact Set.mem_univ _
  have hFactor := existsUnique_actualConstantMap_of_affineChart (r F y e j) x hx
    hC.surjective b (W i) hW
  change (∃! t : Spec (CommRingCat.of K) ⟶ Z, r F y e j ≫ t = v ≫ a) at hFactor
  rwa [hv] at hFactor

end WP.AlgebraicGeometry.MarkedCurves
