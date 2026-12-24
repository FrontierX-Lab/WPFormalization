import Papers.WP.Proof.AlgebraicGeometry.ActualEtaleBranchCanonicalConductorSheafComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineNodeConductorRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedComponentConductorLine

/-! Each actual normalized point over an original node has a genuine
affine étale canonical conductor comparison in the same original
source and normalized target atlases. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra WP.Geometry.SectionConormal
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

set_option maxRecDepth 2700 in
set_option maxHeartbeats 2700000 in
-- Choose a true branch in the prescribed normalized affine frame and compare the exact original towers.
/-- The actual étale affine branch chart of a normalized point over
an original node carries the canonical-conductor comparison of the
same actual canonical atlases, with the actual original maps. -/
theorem exists_actualNormalizedCanonicalConductorComparison_etaleAtNode
    [(N e j).IsSeparated]
    (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
    (G : ∀ y : N e j, ActualRelativeCanonicalModuleFrame (p q e j) y)
    (hNodal : AtWorstNodal q) (hDim : topologicalKrullDim X ≤ 1)
    (y : N e j) (hNode : ¬ SmoothAt q (v e j y)) :
    ∃ (S : CommRingCat) (u : Spec S ⟶ N e j), Etale u ∧ y ∈ Set.range u ∧
      Nonempty ((Scheme.Modules.pullback u).obj
        ((Scheme.Modules.pullback (v e j)).obj (actualCanonicalModuleAtlasLine F)) ≅
        (Scheme.Modules.pullback u).obj
          (actualNormalizedComponentConductorTwist q e j (actualCanonicalModuleAtlasLine G))) := by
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
  obtain ⟨L, hL⟩ := exists_actualNormalizedComponentEtaleBranchNeighbourhood_inOpen
    q e j A a T y J.point hChart (G y).originalOpen (G y).originalOpen_mem
  let r := L.branch
  let W := actualEtaleNodePolynomialBranchRing K T r
  let _ := actualEtaleNodeBranchChartAlgebra K T r
  let _ := actualEtaleNodeBranchGroundAlgebra K T r
  let _ := actualEtaleNodePolynomialBranchAlgebra K T r
  let _ := actualEtaleNodePolynomialBranch_etale K T r
  let _ := actualEtaleNodeBranchOverGround K T r
  let S := Γ(Spec (CommRingCat.of W), L.openBranch.val)
  let m := L.openBranch.property.fromSpec
  let V := L.openBranch.property.isoSpec.inv
  let u := V ≫ L.toComponent
  let _ : Etale L.toComponent := L.toComponent_etale
  let _ : Etale u := inferInstanceAs (Etale (V ≫ L.toComponent))
  let _ : Algebra W S := actualAffineMapAlgebra m
  let _ : Algebra.Etale W S := actualAffineMapAlgebra_etale m
  let _ : Algebra K S := ((algebraMap W S).comp (algebraMap K W)).toAlgebra
  let hS : IsScalarTower K W S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ := hS
  have hM : scalar W S = m := Spec.map_preimage m
  have hBand : Set.range u ⊆ Set.range b := by
    rintro _ ⟨z, rfl⟩
    exact hL ⟨V z, rfl⟩
  let k := IsOpenImmersion.lift b u hBand
  have hk : k ≫ b = u := IsOpenImmersion.lift_fac _ _ _
  let _ : Etale (k ≫ b) := hk ▸ inferInstanceAs (Etale u)
  let _ : Etale k := Etale.of_comp k b
  let _ : Algebra B S := actualAffineMapAlgebra k
  let _ : Algebra.Etale B S := actualAffineMapAlgebra_etale k
  have hK : scalar B S = k := Spec.map_preimage k
  have ha : a ≫ q = scalar K A := (F x).projection_eq
  have hb : b ≫ p q e j = scalar K B := (G y).projection_eq
  have hTower : let _ := actualEtaleNodeGroundAlgebra K T; IsScalarTower K A T := by
    apply actualAffineNodeChart_originalGroundTower
    change scalar A T ≫ scalar K A = _
    exact (congrArg (scalar A T ≫ ·) ha.symm).trans
      ((Category.assoc _ _ _).symm.trans hGround)
  let _ := actualEtaleNodeGroundAlgebra K T
  let _ := hTower
  have hUV : u ≫ v e j = scalar W S ≫ scalar T W ≫ scalar A T ≫ a := by
    change (V ≫ L.toComponent) ≫ v e j = _
    rw [Category.assoc, actualNormalizedComponentEtaleBranchNeighbourhood_over q e j A a T L]
    rw [← Category.assoc V L.openBranch.val.ι]
    change m ≫ scalar T W ≫ scalar A T ≫ a = _
    rw [← hM]
  have hKU : u ≫ p q e j = scalar K S := by
    rw [← Category.assoc, hUV]
    simp only [Category.assoc, ha, scalar_comp_tower]
  have hNS : IsScalarTower K B S := by
    apply groundTower
    rw [hK, ← hb, ← Category.assoc, hk, hKU]
  have hSrc : u ≫ v e j =
      Spec.map (CommRingCat.ofHom ((algebraMap W S).comp
        ((algebraMap T W).comp (algebraMap A T)))) ≫ a := by
    rw [hUV, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    rfl
  have hTgt : u = scalar B S ≫ b := by rw [hK, hk]
  let E := (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv
  let s₀ := algebraMap W S (algebraMap (Polynomial K) W Polynomial.X)
  have hEq : ((d q e j).ker.comap u).ideal ⟨⊤, isAffineOpen_top (Spec S)⟩ =
      Ideal.span {E.symm s₀} := by
    let J := ((d q e j).ker.comap u).ideal ⟨⊤, isAffineOpen_top (Spec S)⟩
    have h : J.map E.toRingHom = Ideal.span {s₀} :=
      actualNormalizedEtaleBranch_conductor_ideal_eq_originalEquation q e j A a T hGround L
    change J = _
    apply Ideal.comap_injective_of_surjective E.symm.toRingHom E.symm.surjective
    have hSpan : (Ideal.span {E.symm s₀}).map E.toRingHom = Ideal.span {s₀} := by
      rw [Ideal.map_span, Set.image_singleton]
      change Ideal.span {E (E.symm s₀)} = _
      rw [E.apply_symm_apply]
    exact (Ideal.map_comap_of_equiv (I := J) E).symm.trans
      (h.trans (hSpan.symm.trans (Ideal.map_comap_of_equiv E)))
  have hReg₀ : IsRegular s₀ :=
    actualRegularPrincipalEquation_algebraMap W _ (actualRegularPrincipalEquation_algebraMap
      (Polynomial K) _ (isRegular_iff_ne_zero'.mpr Polynomial.X_ne_zero) W) S
  have hReg : IsRegular (E.symm s₀) := by
    have hLeft : IsLeftRegular (E.symm s₀) := fun a b h ↦ E.injective
      (hReg₀.left (by simpa only [map_mul, E.apply_symm_apply] using congrArg E h))
    exact ⟨hLeft, hLeft.right_of_commute (fun _ ↦ Commute.all _ _)⟩
  let z := L.openBranch.property.isoSpec.hom L.point
  have hz : u z = y := by
    change L.toComponent ((L.openBranch.property.isoSpec.hom ≫ V) L.point) = y
    rw [Iso.hom_inv_id]
    exact L.point_eq
  refine ⟨S, u, inferInstance, ⟨z, hz⟩, ?_⟩
  exact actualEtaleBranchCanonicalConductorSheafComparison F G x y (v e j) (d q e j)
    T r S u hTower hS hNS hSrc hTgt
    (actualNormalizedComponentConductor_effectiveCartier q e j hNodal hDim) hEq hReg
    (actualNormalizedComponentConductorTwist_homComparison_isIso q e j hNodal hDim u _)

end WP.AlgebraicGeometry.MarkedCurves
