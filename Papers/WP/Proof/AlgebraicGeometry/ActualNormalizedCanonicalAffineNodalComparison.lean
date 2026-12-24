import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalAffineNodalData
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedCanonicalNodalEtaleLocalCover
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineEtaleFaithfullyFlatImageOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierAffineRefinementInsideOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineCartierEquationIsoTransport
import Papers.WP.Proof.AlgebraicGeometry.ActualBranchConductorEquationOverNormalization
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedEtaleBranchNonzeroDerivative
import Papers.WP.Proof.AlgebraicGeometry.ActualRegularPrincipalIdealUnitComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalNormalizationSmooth
import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleOpenFaithfullyFlatChart

/-! The original normalized canonical branch comparison descends to a
genuine affine neighborhood in the actual normalized curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open KaehlerDifferential TensorProduct WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
  {X : Scheme.{0}} [IsReduced X] [IsNoetherian X] [X.IsSeparated]
  (q : X ⟶ Spec (CommRingCat.of K)) [IsProper q]
  {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (j : Fin (n + 1))

private abbrev N := actualIntegralSchemeNormalization (actualReducedCurveComponent (e j))
private abbrev v := actualIntegralSchemeNormalizationMap (actualReducedCurveComponent (e j)) ≫
  actualReducedCurveComponentι (e j)
private abbrev p := v e j ≫ q
private abbrev d := actualNormalizedComponentConductorι q e j
private abbrev scalar (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :=
  Spec.map (CommRingCat.ofHom (algebraMap A B))

omit [IsAlgClosed K] [CharZero K] in
private theorem groundTower {A S : Type} [CommRing A] [CommRing S]
    [Algebra K A] [Algebra A S] [Algebra K S]
    (h : scalar A S ≫ scalar K A = scalar K S) : IsScalarTower K A S := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  rw [← Spec.map_comp] at h
  exact (ConcreteCategory.congr_hom (Spec.map_injective h) x).symm

private theorem scalar_comp_tower (A B C : Type) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    scalar B C ≫ scalar A B = scalar A C := by
  change Spec.map (CommRingCat.ofHom (algebraMap B C)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A B)) = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact (IsScalarTower.algebraMap_eq A B C).symm

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3300000 in
-- Form the actual affine image patch, descend from its faithfully flat original branch, and keep original derivatives.
omit [X.IsSeparated] in
/-- At an original node the exact normalized canonical conductor
comparison descends on an actual normalized affine neighborhood,
with the original fundamental equations over that actual ring. -/
theorem exists_actualNormalizedCanonicalAffineNodalData
    [(N e j).IsSeparated]
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
    (G : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (p q e j) y)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (y : N e j) (hNode : ¬ SmoothAt q (v e j y)) :
    Nonempty (ActualNormalizedCanonicalAffineNodalData q e j F G y) := by
  let x := v e j y
  let A := (F x).ring
  let B := (G y).ring
  let a := (F x).toOriginal
  let b := (G y).toOriginal
  let _ := (F x).ground
  let _ := (G y).ground
  let _ : AlgebraicGeometry.IsReduced (Spec A) := isReduced_of_isOpenImmersion a
  let _ : _root_.IsReduced A := (affine_isReduced_iff A).mp inferInstance
  let _ : IsLocallyNoetherian (Spec A) := isLocallyNoetherian_of_isOpenImmersion a
  let _ : IsNoetherianRing A := isLocallyNoetherian_Spec.mp inferInstance
  obtain ⟨c⟩ := (hNodal x).resolve_left hNode
  obtain ⟨J⟩ := actualAffineNodeConductorChart_exists q a c (F x).point
  let T := J.T
  have hChart : v e j y = (scalar A T ≫ a) J.point := J.point_curve.symm
  have hGround : (scalar A T ≫ a) ≫ q =
      scalar (CoordinateRing K) T ≫ nodeGround K := J.ground_square
  obtain ⟨L⟩ :=
    exists_actualNormalizedComponentEtaleBranchNeighbourhood q e j A a T y J.point hChart
  let r := L.branch
  let W := actualEtaleNodePolynomialBranchRing K T r
  let Q := L.openBranch.val.toScheme
  let g := L.toComponent
  let _ : IsAffine Q := L.openBranch.property
  let _ : Etale g := L.toComponent_etale
  let I : (N e j).Opens := ⟨Set.range g, by rw [← Set.image_univ]; exact g.isOpenMap _ isOpen_univ⟩
  let O := I ⊓ ((G y).originalOpen ⊓ (v e j) ⁻¹ᵁ (F x).originalOpen)
  have hO : y ∈ O :=
    ⟨⟨L.point, L.point_eq⟩, (G y).originalOpen_mem, (F x).originalOpen_mem⟩
  obtain ⟨U, c₀, hy, hU, hIdeal, hReg⟩ := exists_actualCartierAffineRefinementInsideOpen
    (d q e j).ker (actualNormalizedComponentConductor_effectiveCartier q e j hNodal hDim) hO
  let Y := U.val.toScheme
  let P := pullback g U.val.ι
  let gp := pullback.snd g U.val.ι
  let gn := pullback.fst g U.val.ι
  let _ : IsAffine Y := U.property
  let _ : IsAffine P := actualAffineSource_pullbackAffineImageOpen_isAffine g U
  let R := Γ(Y, ⊤)
  let S := Γ(P, ⊤)
  let kR := Y.isoSpec.inv ≫ U.val.ι
  let kS := P.isoSpec.inv ≫ gp ≫ U.val.ι
  let w := P.isoSpec.inv ≫ gn ≫ L.openBranch.val.ι
  have hF : gp.appTop.hom.FaithfullyFlat :=
    actualAffineEtaleSource_pullbackAffineImageOpen_faithfullyFlat g U (fun _ hx ↦ (hU hx).1)
  let _ : Algebra R S := gp.appTop.hom.toAlgebra
  let _ : Module.FaithfullyFlat R S := hF
  let _ : Algebra.Etale R S :=
    HasRingHomProperty.appTop (P := @Etale) gp inferInstance
  let alWS : Algebra W S := actualAffineMapAlgebra w
  let _ := alWS
  let _ : Algebra.Etale W S := actualAffineMapAlgebra_etale w
  have hRS : scalar R S ≫ kR = kS := by
    change Spec.map gp.appTop ≫ (Y.isoSpec.inv ≫ U.val.ι) = _
    rw [← Category.assoc, Scheme.isoSpec_inv_naturality gp]
    rfl
  let _ := actualEtaleNodeBranchChartAlgebra K T r
  let alKW := actualEtaleNodeBranchGroundAlgebra K T r
  let _ := alKW
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  let _ := actualEtaleNodePolynomialBranch_etale K T r
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := actualEtaleNodeBranchOverGround K T r
  have ha : a ≫ q = scalar K A := (F x).projection_eq
  have hb : b ≫ p q e j = scalar K B := (G y).projection_eq
  have hTower : IsScalarTower K A T := by
    apply actualAffineNodeChart_originalGroundTower
    change scalar A T ≫ scalar K A = _
    exact (congrArg (scalar A T ≫ ·) ha.symm).trans
      ((Category.assoc _ _ _).symm.trans hGround)
  let _ := hTower
  let alKS : Algebra K S := ((algebraMap W S).comp (algebraMap K W)).toAlgebra
  let _ := alKS
  let hWS := @IsScalarTower.of_algebraMap_eq K W S _ _ _ alKW alWS alKS fun _ ↦ rfl
  let _ := hWS
  have hw : scalar W S = w := Spec.map_preimage w
  have hSQ : kS = P.isoSpec.inv ≫ gn ≫ g := by
    change P.isoSpec.inv ≫ pullback.snd g U.val.ι ≫ U.val.ι =
      P.isoSpec.inv ≫ pullback.fst g U.val.ι ≫ g
    rw [pullback.condition]
  have hSV : kS ≫ v e j = scalar W S ≫ scalar T W ≫ scalar A T ≫ a := by
    rw [hSQ, Category.assoc, Category.assoc,
      actualNormalizedComponentEtaleBranchNeighbourhood_over q e j A a T L]
    change P.isoSpec.inv ≫ gn ≫ L.openBranch.val.ι ≫ scalar T W ≫ scalar A T ≫ a = _
    have h := congrArg (fun l ↦ l ≫ scalar T W ≫ scalar A T ≫ a) hw.symm
    simpa only [w, Category.assoc] using h
  have hSK : kS ≫ p q e j = scalar K S := by
    rw [← Category.assoc, hSV]
    simp only [Category.assoc, ha, scalar_comp_tower]
  let ground := actualAffineMapAlgebra (kR ≫ p q e j)
  let _ : Algebra K R := ground
  have hRK : scalar K R = kR ≫ p q e j := Spec.map_preimage _
  have hKRS : IsScalarTower K R S := by
    apply groundTower
    rw [hRK, ← Category.assoc, hRS, hSK]
  let _ := hKRS
  have huA : Set.range (kR ≫ v e j) ⊆ Set.range a := by
    rintro _ ⟨z, rfl⟩
    exact (hU (Y.isoSpec.inv z).property).2.2
  let iA := IsOpenImmersion.lift a (kR ≫ v e j) huA
  have hiA : iA ≫ a = kR ≫ v e j := IsOpenImmersion.lift_fac _ _ _
  let _ : Algebra A R := actualAffineMapAlgebra iA
  have hRA : scalar A R = iA := Spec.map_preimage _
  have hAS (z : A) : algebraMap R S (algebraMap A R z) =
      algebraMap W S (algebraMap T W (algebraMap A T z)) := by
    have h : (scalar R S ≫ scalar A R) ≫ a = (scalar W S ≫ scalar T W ≫ scalar A T) ≫ a := by
      rw [Category.assoc, hRA, hiA, ← Category.assoc, hRS, hSV]
      simp only [Category.assoc]
    have h' := (cancel_mono a).mp h
    change Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A R)) =
      Spec.map (CommRingCat.ofHom (algebraMap W S)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap T W)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap A T)) at h'
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp] at h'
    exact ConcreteCategory.congr_hom (Spec.map_injective h') z
  have hRB_range : Set.range kR ⊆ Set.range b := by
    rintro _ ⟨z, rfl⟩
    exact (hU (Y.isoSpec.inv z).property).2.1
  let iB := IsOpenImmersion.lift b kR hRB_range
  have hiB : iB ≫ b = kR := IsOpenImmersion.lift_fac _ _ _
  let _ : IsOpenImmersion (iB ≫ b) := hiB ▸ inferInstanceAs (IsOpenImmersion kR)
  let _ : IsOpenImmersion iB := IsOpenImmersion.of_comp iB b
  let _ : Algebra B R := actualAffineMapAlgebra iB
  let _ : Algebra.Etale B R := actualAffineMapAlgebra_etale iB
  have hRB : scalar B R = iB := Spec.map_preimage _
  let _ : IsScalarTower K B R := groundTower
    (by rw [hRB, ← hb, ← Category.assoc, hiB, hRK])
  let _ : SmoothOfRelativeDimension 1 (p q e j) := by
    rw [p, Category.assoc]
    exact actualReducedCurveComponentNormalization_smoothOfRelativeDimension q hNodal e j
  have hRP : SmoothOfRelativeDimension 1 (scalar K R) := by
    rw [hRK]
    exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (kR ≫ p q e j))
  let Lr : ActualRelativeAffineCanonicalLine K R := .smooth hRP
  let G₀ : R ≃ₗ[R] Ω[R⁄K] := (AlgebraTensorModule.rid B R R).symm ≪≫ₗ
    AlgebraTensorModule.congr (LinearEquiv.refl R R) (G y).frame ≪≫ₗ
    ((G y).line.extensionCompare (T := R) Lr).val ≪≫ₗ TensorProduct.lid R Ω[R⁄K]
  obtain ⟨cTop, hTop, hTopReg⟩ := actualCartierEquation_on_open (d q e j).ker U c₀ hIdeal
    (isRightRegular_iff_mem_nonZeroDivisorsRight.mp hReg.right)
  obtain ⟨cR, hCR, hCRReg⟩ := actualAffineCartierEquation_SpecCoefficient
    ((d q e j).ker.comap U.val.ι) cTop hTop hTopReg
  have hEqR : (((d q e j).ker.comap kR).ideal ⟨⊤, isAffineOpen_top (Spec R)⟩).map
      (Scheme.ΓSpecIso R).hom.hom = Ideal.span {cR} := by
    dsimp only [kR]
    rw [Scheme.IdealSheafData.comap_comp]
    exact hCR
  let s := algebraMap W S (algebraMap (Polynomial K) W Polynomial.X)
  have hKNorm : kS ≫ actualNormalizationComponentι q e j =
      w ≫ actualEtaleNodePolynomialBranchMap K T r ≫
        actualGenericNormalization_nodeChartToGlobal A a T := by
    rw [hSQ, Category.assoc, Category.assoc, L.normalization_eq]
    simp only [w, Category.assoc]
    rfl
  have hEqS : (((d q e j).ker.comap kS).ideal ⟨⊤, isAffineOpen_top (Spec S)⟩).map
      (Scheme.ΓSpecIso S).hom.hom = Ideal.span {s} :=
    actualBranchConductorEquation_overOriginalNormalization q e j A a T r hGround kS w hKNorm
  have hIdealMap : Ideal.span {s} = Ideal.span {algebraMap R S cR} := by
    rw [← hEqS, ← hRS, Scheme.IdealSheafData.comap_comp]
    have h := actualSpecIdealSheaf_comap_map_ΓSpecIso (algebraMap R S) ((d q e j).ker.comap kR)
    refine h.trans ((congrArg (Ideal.map (algebraMap R S)) hEqR).trans ?_)
    rw [Ideal.map_span, Set.image_singleton]
  have hRegS : IsRegular s :=
    actualRegularPrincipalEquation_algebraMap W _
      (actualRegularPrincipalEquation_algebraMap (Polynomial K) _
        (isRegular_iff_ne_zero'.mpr Polynomial.X_ne_zero) W) S
  obtain ⟨z, hz⟩ := exists_actualUnit_of_equalRegularPrincipalIdeals hRegS hIdealMap.symm
  let _ : Nonempty Y := ⟨⟨y, hy⟩⟩
  let _ : IsIntegral Y := isIntegral_of_isOpenImmersion U.val.ι
  let _ : IsDomain R := inferInstance
  let _ : Nontrivial S := (FaithfulSMul.algebraMap_injective R S).nontrivial
  obtain ⟨z₀, hz₀⟩ := exists_actualEtaleNodeBranch_originalSourceFunction_derivative_nonzero
    K T r hTower hWS (A := A) (S := S)
  have hDz₀ : D K R (algebraMap A R z₀) ≠ 0 := by
    intro h
    apply hz₀
    rw [← hAS z₀]
    have H := congrArg (KaehlerDifferential.map K K R S) h
    rw [KaehlerDifferential.map_D, map_zero] at H
    exact H
  obtain ⟨E, hE⟩ := exists_actualNormalizedCanonicalComparison_affineDescended K A T r R S
    hTower hAS hWS (F x).line (F x).frame G₀ cR hCRReg z hz z₀ hDz₀
  exact ⟨{
    openSet := U
    point_mem := hy
    toFrame := iA
    over_original := hiA.symm
    toNormalizedFrame := iB
    over_normalized := hiB.symm
    ground := ground
    over_ground := hRK.symm
    generator := cR
    regular := hCRReg
    trueIdeal := hEqR
    comparison := E
    comparison_D := hE }⟩

end WP.AlgebraicGeometry.MarkedCurves
