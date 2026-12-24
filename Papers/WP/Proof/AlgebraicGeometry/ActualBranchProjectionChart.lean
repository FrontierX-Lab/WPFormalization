import Papers.WP.Proof.AlgebraicGeometry.ActualReducedStableBranchedCover
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalProjectionAllSingularJets

/-! The value of the actual projected point is the residue of the prescribed jet. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open TopologicalSpace IsLocalRing
open WP.Geometry.NonzeroProjectiveLine WP.Geometry.ProjectiveNodeComponents
open WP.Geometry.GroundSections StableBranchCover

variable {K : Type} [Field K] {X : Scheme.{0}} {g n : ℕ}
local notation "L" => projectiveLine K
local notation "π" => lineStructureMorphism K
local notation "k" => Spec (CommRingCat.of K)

open ActualRelativeCanonicalModuleFrame

private theorem chart_preimage (q : X ⟶ k) {V : X.Opens} (hV : IsAffineOpen V)
    (β : Γ(X, V)) (a : K) :
    letI := actualOpenGroundAlgebra q V
    let f := sectionMorphism (V.ι ≫ q) (V.topIso.inv β)
    Spec.preimage (hV.isoSpec.inv ≫ f) (Polynomial.X - Polynomial.C a) =
      β - algebraMap K Γ(X, V) a := by
  let _ := actualOpenGroundAlgebra q V
  let f := sectionMorphism (V.ι ≫ q) (V.topIso.inv β)
  let e := Spec.preimage (hV.isoSpec.inv ≫ f)
  let c := CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)
  have hc : c ≫ e = affineGroundConstants q V := by
    rw [← specPreimage_affineGroundConstants hV]
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc,
      sectionMorphism_ground, ← Category.assoc, hV.isoSpec_inv_ι]
  have he : e Polynomial.X = β := by
    have h := Scheme.ΓSpecIso_inv_naturality e
    rw [Spec.map_preimage, Scheme.Hom.comp_appTop, ← Category.assoc,
      sectionMorphism_coordinates, hV.isoSpec_inv_appTop] at h
    have hh := ConcreteCategory.congr_hom h Polynomial.X
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso Γ(X, V)).inv).injective
    change _ = (Scheme.ΓSpecIso Γ(X, V)).inv β
    refine hh.trans ?_
    change (Scheme.ΓSpecIso Γ(X, V)).inv (V.topIso.hom
      (Polynomial.eval₂ (constants (V.ι ≫ q)).hom (V.topIso.inv β) Polynomial.X)) = _
    rw [Polynomial.eval₂_X, Iso.inv_hom_id_apply]
  change e (Polynomial.X - Polynomial.C a) = _
  rw [map_sub, he]
  exact congrArg (β - ·) (ConcreteCategory.congr_hom hc a)

theorem projection_value (q : X ⟶ k) {V : X.Opens} (hV : IsAffineOpen V)
    (β : Γ(X, V)) (E : X ⟶ L)
    (h : V.ι ≫ E = sectionMorphism (V.ι ≫ q) (V.topIso.inv β) ≫ linePolynomialChart K true)
    (x y : V.toScheme) (he : E (V.ι x) = E (V.ι y)) (a : K) :
    letI := actualOpenGroundAlgebra q V
    β - algebraMap K Γ(X, V) a ∈ (hV.isoSpec.hom x).asIdeal →
      β - algebraMap K Γ(X, V) a ∈ (hV.isoSpec.hom y).asIdeal := by
  let f := sectionMorphism (V.ι ≫ q) (V.topIso.inv β)
  let e := Spec.preimage (hV.isoSpec.inv ≫ f)
  have hxy : f x = f y := by
    apply (linePolynomialChart K true).isOpenEmbedding.injective
    change (V.ι ≫ E) x = (V.ι ≫ E) y at he
    rw [h] at he
    exact he
  have h' : Spec.map e (hV.isoSpec.hom x) = Spec.map e (hV.isoSpec.hom y) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Spec.map_preimage,
      Iso.hom_inv_id_assoc]
    exact hxy
  let _ := actualOpenGroundAlgebra q V
  rw [← chart_preimage q hV β a]
  change Polynomial.X - Polynomial.C a ∈ (Spec.map e (hV.isoSpec.hom x)).asIdeal →
    Polynomial.X - Polynomial.C a ∈ (Spec.map e (hV.isoSpec.hom y)).asIdeal
  rw [h']
  exact id


end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
