import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedEtaleLocalizedCanonical
import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizedNodeBranchSmoothGround
import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalAffineFrameSheafReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealAffinePullbackFrame
import Papers.WP.Proof.AlgebraicGeometry.AffineLineCoactionEffectiveDescent

/-! The actual affine étale branch comparison, on the original source
and normalized target canonical atlas sheaves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory KaehlerDifferential
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X N D : Scheme.{0}} [X.IsSeparated] [N.IsSeparated]
  {q : X ⟶ Spec (CommRingCat.of K)} {p : N ⟶ Spec (CommRingCat.of K)}
  (F : ∀ x : X, ActualRelativeCanonicalModuleFrame q x)
  (G : ∀ y : N, ActualRelativeCanonicalModuleFrame p y)
  (x : X) (y : N) (v : N ⟶ X) (d : D ⟶ N) [IsClosedImmersion d]

private abbrev A := (F x).ring
private abbrev B := (G y).ring
private abbrev C := actualCanonicalModuleAtlasLine F
private abbrev M := actualCanonicalModuleAtlasLine G

variable (T : Type) [CommRing T] [Algebra (A F x) T] [Algebra.Etale (A F x) T]
  [Algebra (CoordinateRing K) T] [Algebra.Etale (CoordinateRing K) T] (r : Bool)

private abbrev W := actualEtaleNodePolynomialBranchRing K T r
private abbrev a :=
  let _ := actualEtaleNodePolynomialBranchAlgebra (K := K) T r
  algebraMap (Polynomial K) (W (K := K) T r) Polynomial.X

variable (S : Type) [CommRing S] [Algebra (W (K := K) T r) S] [Algebra.Etale (W (K := K) T r) S]
  [Algebra (B G y) S] [Algebra.Etale (B G y) S] [Algebra K S]
  (u : Spec (CommRingCat.of S) ⟶ N)

private abbrev V := Spec (CommRingCat.of S)

set_option maxRecDepth 2600 in
set_option maxHeartbeats 2300000 in
-- Compare the actual source and target affine tilde modules using the literal conductor generator in Γ.
/-- On an actual affine étale branch chart with its genuine original
canonical frames and actual Cartier equation, the original
canonical pullback agrees with the genuine normalized conductor
twist. -/
theorem actualEtaleBranchCanonicalConductorSheafComparison
    (hTower : let _ := (F x).ground; let _ := actualEtaleNodeGroundAlgebra K T
      IsScalarTower K (A F x) T)
    (hS : let _ := actualEtaleNodeBranchGroundAlgebra (K := K) T r
      IsScalarTower K (W (K := K) T r) S)
    (hNS : let _ := (G y).ground; IsScalarTower K (B G y) S)
    (hSource : let _ := actualEtaleNodeBranchChartAlgebra (K := K) T r
      u ≫ v = Spec.map (CommRingCat.ofHom
        ((algebraMap (W (K := K) T r) S).comp
        ((algebraMap T (W (K := K) T r)).comp (algebraMap (A F x) T)))) ≫ (F x).toOriginal)
    (hTarget : u = Spec.map (CommRingCat.ofHom (algebraMap (B G y) S)) ≫ (G y).toOriginal)
    (hCartier : ∀ z : N, ∃ (U : N.affineOpens) (t : Γ(N, U.val)), z ∈ U.val ∧
      d.ker.ideal U = Ideal.span {t} ∧ t ∈ nonZeroDivisorsRight Γ(N, U.val))
    (hEq :
      let s := (Scheme.ΓSpecIso (CommRingCat.of S)).inv
        (algebraMap (W (K := K) T r) S (a (K := K) T r))
      (d.ker.comap u).ideal ⟨⊤, isAffineOpen_top (V S)⟩ = Ideal.span {s})
    (hReg : IsRegular ((Scheme.ΓSpecIso (CommRingCat.of S)).inv
      (algebraMap (W (K := K) T r) S (a (K := K) T r))))
    (hHom : IsIso (comparison u (ideal d) (M G))) :
    Nonempty ((Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback v).obj (C F)) ≅
      (Scheme.Modules.pullback u).obj (homSheaf N (ideal d) (M G))) := by
  let _ := (F x).ground
  let _ := (G y).ground
  let _ := actualEtaleNodeBranchChartAlgebra (K := K) T r
  let _ := hNS
  let R := W (K := K) T r
  let V₀ := V S
  let α := algebraMap (A F x) T
  let β := algebraMap T R
  let γ := algebraMap R S
  let ζ := algebraMap (B G y) S
  let L := (F x).line
  let L' := (G y).line
  let E₀ := (Scheme.Modules.pullbackComp u v).app (C F) ≪≫
    (Scheme.Modules.pullbackCongr hSource).app (C F) ≪≫
    actualCanonicalModuleAtlasLine_affineFrameTripleScalarIso F x α β γ
  let E₁ := actualNormalizedEtaleLocalizedCanonicalIso K T r hTower L S hS
  have hR : IsRegular (γ (a (K := K) T r)) := by
    let e := (Scheme.ΓSpecIso (CommRingCat.of S)).commRingCatIsoToRingEquiv
    have hLeft : IsLeftRegular (γ (a (K := K) T r)) := by
      intro a b hab
      apply e.symm.injective
      apply hReg.left
      exact (map_mul e.symm _ _).symm.trans ((congrArg e.symm hab).trans (map_mul e.symm _ _))
    exact ⟨hLeft, hLeft.right_of_commute (fun _ ↦ Commute.all _ _)⟩
  let eΩ := actualPrincipalIdealHom_eval S (γ (a (K := K) T r)) hR Ω[S⁄K]
  let P := L.coefficientModule
  let P₁ := ModuleCat.of T (T ⊗[A F x] P)
  let P₂ := ModuleCat.of R (R ⊗[T] P₁)
  let a₁ := eqToIso (WP.AlgebraicGeometry.affineCoefficientExtension_obj (S := T) P)
  let a₂ := eqToIso (WP.AlgebraicGeometry.affineCoefficientExtension_obj (S := R) P₁)
  let a₃ := eqToIso (WP.AlgebraicGeometry.affineCoefficientExtension_obj (S := S) P₂)
  let eS := (ModuleCat.extendScalars β ⋙ ModuleCat.extendScalars γ).mapIso a₁ ≪≫
    (ModuleCat.extendScalars γ).mapIso a₂ ≪≫ a₃ ≪≫ (E₁ ≪≫ₗ eΩ).toModuleIso
  let E₁' := (AlgebraicGeometry.tilde.functor (CommRingCat.of S)).mapIso eS
  obtain ⟨t, ht⟩ := actualCartierIdeal_affinePullbackFrame d u hCartier _ hEq hReg
  let Z := (Scheme.Modules.pullback u).obj (M G)
  let E₂ := asIso (comparison u (ideal d) (M G)) ≪≫
    homIso V₀ t.symm (Iso.refl Z) ≪≫ homUnitIso V₀ Z
  let hSmooth := actualEtaleNodeBranchRefinement_smoothOfRelativeDimension K T r S hS
  let Sline : ActualRelativeAffineCanonicalLine K S := .smooth hSmooth
  let eN := (L'.extensionCompare (T := S) Sline).val ≪≫ₗ
    TensorProduct.lid S Ω[S⁄K]
  let eN₀ := eqToIso (WP.AlgebraicGeometry.affineCoefficientExtension_obj
    (S := S) L'.coefficientModule)
  let E₃ := (Scheme.Modules.pullbackCongr hTarget).app (M G) ≪≫
    actualCanonicalModuleAtlasLine_affineFrameScalarIso G y ζ ≪≫
    (AlgebraicGeometry.tilde.functor (CommRingCat.of S)).mapIso (eN₀ ≪≫ eN.toModuleIso)
  exact ⟨E₀ ≪≫ E₁' ≪≫ E₃.symm ≪≫ E₂.symm⟩

end WP.AlgebraicGeometry.MarkedCurves
