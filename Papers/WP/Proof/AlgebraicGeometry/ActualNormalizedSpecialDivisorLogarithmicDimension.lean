import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedPositiveGenusLogarithmicSection
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedSpecialDivisorIdealFrames
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedSpecialDivisorCohomology
import Papers.WP.Proof.AlgebraicGeometry.ActualClosedDivisorNativeConnecting
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalGlobalHomLaurentDual
import Papers.WP.Proof.AlgebraicGeometry.ActualFramedLineSectionAtRationalPoint

/-! Native duality and the genuine closed divisor sequence give a
lower bound for the logarithmic section space on an original
normalized component, including the genus-zero case. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {X : Scheme.{0}}
  [IsReduced X] [IsNoetherian X] (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {m n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X)
  (s : Fin m → (Spec (CommRingCat.of K) ⟶ X)) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev r := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j) ≫ q
private abbrev d (hMark : ∀ k, s k ≫ q = 𝟙 _) :=
  actualNormalizedComponentSpecialDivisorι q e s j hMark

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1900000 in
-- Read both actual divisor and ambient section dimensions in the native connecting inequality.
/-- On the original normalized component there are at least two
independent genuine logarithmic sections whenever its true
branch-and-mark divisor contains at least three geometric points. -/
theorem actualNormalizedSpecialDivisorLogarithmic_finrank_ge_two
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (hPts : 3 ≤ Nat.card ↥(actualNormalizedComponentSpecialDivisor q e s j hMark)) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let L := homSheaf (N e j) (ideal (d q e s j hMark)) (actualCanonicalModuleAtlasLine A)
    2 ≤ Module.finrank K (((affineGroundModuleSheafFunctor (r q e j)).obj L).obj.obj (op ⊤)) := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let P := actualNormalizedComponentPrestableFieldFibre q e j hNodal
  let _ : IsProper (r q e j) := P.proper
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let δ := d q e s j hMark
  let D := actualNormalizedComponentSpecialDivisor q e s j hMark
  let I := ideal δ
  let _ : I.IsLocallyFree :=
    actualNormalizedComponentSpecialDivisorIdeal_locallyFree q e s j hMark hNodal hDim
  let _ : I.IsQuasicoherent := inferInstance
  choose U hU F using actualNormalizedComponentSpecialDivisorIdeal_rankOneFrames q e s j
    hMark hNodal hDim
  let W (x : N e j) := (U x).val
  have hW : iSup W = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hU x⟩
  let F₁ (x : N e j) := (F x).some
  let _ : Module.Finite K (actualNativeAffineModuleCohomology (r q e j) I 1) :=
    actualNodalCurve_framedModule_nativeH1_finite (r q e j) P I W F₁ hW
  obtain ⟨E⟩ := exists_actualPrestableCanonicalGlobalHomSectionsEquivNativeH1Dual
    (r q e j) P A I W F₁ hW
  let e0 := actualGroundUnitGlobalSectionsEquivConstants (r q e j) P.constants
  let _ : Module.Finite K
      (((affineGroundModuleSheafFunctor (r q e j)).obj (unit (N e j))).obj.obj (op ⊤)) :=
    Module.Finite.of_surjective e0.toLinearMap e0.surjective
  have hAmbient : Module.finrank K
      (((affineGroundModuleSheafFunctor (r q e j)).obj (unit (N e j))).obj.obj (op ⊤)) = 1 :=
    e0.finrank_eq.symm.trans (Module.finrank_self K)
  let _ : IsReduced D := actualNormalizedComponentSpecialDivisor_isReduced q e s j hMark
  let _ : Finite ↥D := actualNormalizedComponentSpecialDivisor_finite q e s j hMark hNodal hDim
  let _ : LocallyOfFiniteType (δ ≫ r q e j) := inferInstance
  let eD := actualFiniteReducedFieldScheme_globalSectionsLinearEquiv (δ ≫ r q e j)
  let _ : Module.Finite K (((affineGroundModuleSheafFunctor (δ ≫ r q e j)).obj (unit D)).obj.obj
      (op ⊤)) := Module.Finite.of_surjective eD.symm.toLinearMap eD.symm.surjective
  have hD : Module.finrank K
      (((affineGroundModuleSheafFunctor (δ ≫ r q e j)).obj (unit D)).obj.obj (op ⊤)) =
      Nat.card ↥D :=
    actualNormalizedComponentSpecialDivisor_globalSections_finrank q e s j hMark hNodal hDim
  have h := actualClosedDivisorNativeConnecting_finrank_le (r q e j) δ
  rw [hD, hAmbient] at h
  change 2 ≤ Module.finrank K (((affineGroundModuleSheafFunctor (r q e j)).obj
    (homSheaf (N e j) I (actualCanonicalModuleAtlasLine A))).obj.obj (op ⊤))
  rw [E.finrank_eq]
  change 2 ≤ Module.finrank K (Module.Dual K (actualNativeAffineModuleCohomology (r q e j) I 1))
  rw [Subspace.dual_finrank_eq]
  change Nat.card ↥D ≤ 1 + Module.finrank K (actualNativeAffineModuleCohomology (r q e j) I 1) at h
  change 3 ≤ Nat.card ↥D at hPts
  omega

set_option maxRecDepth 2500 in
set_option maxHeartbeats 1800000 in
-- The actual ideal and canonical module frames give the genuine internal Hom frame at the point.
/-- When the actual branch-and-mark divisor has at least three
points, there is a genuine nonzero logarithmic section vanishing at
any specified rational point of that original normalized component. -/
theorem exists_actualNormalizedSpecialDivisorLogarithmicSection_zeroAtRationalPoint
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    (hPts : 3 ≤ Nat.card ↥(actualNormalizedComponentSpecialDivisor q e s j hMark))
    (p : Spec (CommRingCat.of K) ⟶ N e j) (hp : p ≫ r q e j = 𝟙 _) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let L := homSheaf (N e j) (ideal (d q e s j hMark)) (actualCanonicalModuleAtlasLine A)
    ∃ t : unit (N e j) ⟶ L, t ≠ 0 ∧ (Scheme.Modules.pullback p).map t = 0 := by
  let _ := actualNormalizedComponent_isSeparated q e j hNodal
  let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
  let I := ideal (d q e s j hMark)
  let M := actualCanonicalModuleAtlasLine A
  let L := homSheaf (N e j) I M
  let x := p (IsLocalRing.closedPoint K)
  choose U hU F using actualNormalizedComponentSpecialDivisorIdeal_rankOneFrames q e s j
    hMark hNodal hDim
  let W (y : N e j) := (U y).val
  have hW : iSup W = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    exact Opens.mem_iSup.mpr ⟨y, hU y⟩
  let Ox := Scheme.Modules.overFunctorEquiv (W x)
  let α : I.restrict (W x).ι ≅ unit (W x).toScheme := (Ox.app I).symm ≪≫
    (Scheme.Modules.overEquiv (W x)).functor.mapIso (F x).some ≪≫
    Ox.app (unit (N e j)) ≪≫ Scheme.Modules.restrictUnitIso (W x).ι
  let E₁ := actualLocalUnitFrame_rationalFibre I (W x) α p (hU x)
  let E₂ := actualLocalUnitFrame_rationalFibre M (A x).originalOpen
    (actualCanonicalModuleAtlasLine_frame A x) p (A x).originalOpen_mem
  let β := WP.Geometry.ModuleHomSheaf.Pullback.comparison p I M
  let _ : IsIso β := comparison_isIso_of_unit_frames (N e j) I M p W hW (fun y ↦ (F y).some)
  let Z := Spec (CommRingCat.of K)
  let E : (Scheme.Modules.pullback p).obj L ≅ unit Z :=
    asIso β ≪≫ WP.Geometry.ModuleHomSheaf.Pullback.homIso Z E₁ E₂ ≪≫ homUnitIso Z (unit Z)
  exact exists_actualFramedLine_nonzeroSection_zeroAtRationalPoint (r q e j) L p hp E
    (actualNormalizedSpecialDivisorLogarithmic_finrank_ge_two q e s j hMark hNodal hDim hPts)

/-- An original stable genus-zero normalized component has a
nonzero genuine logarithmic section vanishing at any specified
rational point of that component. -/
theorem exists_actualStableGenusZeroNormalizedLogarithmicSection_zeroAtRationalPoint
    [PreconnectedSpace X] [Finite (MarkedFamilyIso q q s s)]
    (hMark : ∀ k, s k ≫ q = 𝟙 _) (hNodal : AtWorstNodal q)
    (hDim : topologicalKrullDim X ≤ 1)
    {g : ℕ} (hRange : 2 < 2 * g + m)
    (hGenus : Module.finrank K (nativeStructureCohomology q 1) = g)
    (hZero : Module.finrank K (nativeStructureCohomology (r q e j) 1) = 0)
    (p : Spec (CommRingCat.of K) ⟶ N e j) (hp : p ≫ r q e j = 𝟙 _) :
    let _ := actualNormalizedComponent_isSeparated q e j hNodal
    let A := actualNormalizedComponentCanonicalModuleFrame q e j hNodal
    let L := homSheaf (N e j) (ideal (d q e s j hMark)) (actualCanonicalModuleAtlasLine A)
    ∃ t : unit (N e j) ⟶ L, t ≠ 0 ∧ (Scheme.Modules.pullback p).map t = 0 := by
  have h := actualNormalizedStableLogarithmicDegreeBound q e s j hNodal hDim hMark hRange hGenus
  change 2 < 2 * Module.finrank K (nativeStructureCohomology (r q e j) 1) +
    Nat.card ↥(actualNormalizedComponentSpecialDivisor q e s j hMark) at h
  rw [hZero, mul_zero, zero_add] at h
  exact exists_actualNormalizedSpecialDivisorLogarithmicSection_zeroAtRationalPoint
    q e s j hMark hNodal hDim h p hp

end WP.AlgebraicGeometry.MarkedCurves
