import Papers.WP.Proof.Geometry.Node.PolynomialAffineAutomorphismRigidity
import Papers.WP.Proof.Geometry.Node.ProjectiveLineInfinityComplement
import Papers.WP.Proof.Geometry.Node.ProjectiveLineIntegral
import Papers.WP.Proof.Geometry.Node.ProjectiveNonzeroFibreSmooth
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! Three-point rigidity for arbitrary K-scheme automorphisms of the fixed actual P¹.
No projective-linear classification or density of rational points is assumed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveLineRigidity
open AlgebraicGeometry CategoryTheory Polynomial
open ProjectiveNodeComponents ProjectiveLineSpecialPoints
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

def spectrumRingEquiv
    (a : Spec (CommRingCat.of (Polynomial K)) ≅ Spec (CommRingCat.of (Polynomial K))) :
    Polynomial K ≃+* Polynomial K :=
  { (Spec.preimage a.hom).hom with
    invFun := (Spec.preimage a.inv).hom
    left_inv := by
      intro p
      have h := congrArg (fun f : Spec (CommRingCat.of (Polynomial K)) ⟶
        Spec (CommRingCat.of (Polynomial K)) => (Spec.preimage f).hom p) a.inv_hom_id
      simp only [Spec.preimage_comp, Spec.preimage_id] at h
      exact h
    right_inv := by
      intro p
      have h := congrArg (fun f : Spec (CommRingCat.of (Polynomial K)) ⟶
        Spec (CommRingCat.of (Polynomial K)) => (Spec.preimage f).hom p) a.hom_inv_id
      simp only [Spec.preimage_comp, Spec.preimage_id] at h
      exact h }

def spectrumAlgEquiv
    (a : Spec (CommRingCat.of (Polynomial K)) ≅ Spec (CommRingCat.of (Polynomial K)))
    (hK : a.hom ≫ Spec.map (CommRingCat.ofHom (C : K →+* Polynomial K)) =
      Spec.map (CommRingCat.ofHom (C : K →+* Polynomial K))) :
    Polynomial K ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofRingEquiv (f := spectrumRingEquiv K a) (by
    intro r
    have h := congrArg (fun f : Spec (CommRingCat.of (Polynomial K)) ⟶
      Spec (CommRingCat.of K) => (Spec.preimage f).hom r) hK
    simp only [Spec.preimage_comp, Spec.preimage_map] at h
    exact h)

theorem spectrumAlgEquiv_spec
    (a : Spec (CommRingCat.of (Polynomial K)) ≅ Spec (CommRingCat.of (Polynomial K)))
    (hK : a.hom ≫ Spec.map (CommRingCat.ofHom (C : K →+* Polynomial K)) =
      Spec.map (CommRingCat.ofHom (C : K →+* Polynomial K))) :
    Spec.map (CommRingCat.ofHom (spectrumAlgEquiv K a hK).toRingHom) = a.hom :=
  Spec.map_preimage a.hom

theorem restriction_eval (e : projectiveLine K ≅ projectiveLine K)
    (hinf : infinityPoint K ≫ e.hom = infinityPoint K)
    (hK : e.hom ≫ NonzeroProjectiveLine.lineStructureMorphism K =
      NonzeroProjectiveLine.lineStructureMorphism K)
    (r : K) (hr : affinePoint K r ≫ e.hom = affinePoint K r) :
    Polynomial.eval r
      (spectrumAlgEquiv K (polynomialRestriction K e hinf)
        (polynomialRestriction_ground K e hinf hK) X) = r := by
  let : IsOpenImmersion (lineChartEmbedding K) := lineChartEmbedding_isOpenImmersion K
  have hs : Spec.map (CommRingCat.ofHom (Polynomial.aeval r : Polynomial K →ₐ[K] K).toRingHom) ≫
      (polynomialRestriction K e hinf).hom =
      Spec.map (CommRingCat.ofHom (Polynomial.aeval r : Polynomial K →ₐ[K] K).toRingHom) := by
    apply (cancel_mono (lineChartEmbedding K)).mp
    rw [Category.assoc, polynomialRestriction_embedding]
    exact hr
  rw [← spectrumAlgEquiv_spec K _ (polynomialRestriction_ground K e hinf hK),
    ← Spec.map_comp] at hs
  have hx := congrArg (fun f : CommRingCat.of (Polynomial K) ⟶ CommRingCat.of K => f.hom X)
    (Spec.map_injective hs)
  change Polynomial.eval r
    (spectrumAlgEquiv K (polynomialRestriction K e hinf)
      (polynomialRestriction_ground K e hinf hK) X) = Polynomial.eval r X at hx
  simpa only [Polynomial.eval_X] using hx

theorem lineStructure_proper : IsProper (NonzeroProjectiveLine.lineStructureMorphism K) := by
  let : IsProper (ProjectiveScalarFibre.structureMorphism K (1 : K)) :=
    ProjectiveScalarFibre.structureMorphism_proper K 1
  rw [← NonzeroProjectiveLine.fibreIso_inv_ground K 1 one_ne_zero]
  infer_instance

theorem primary_dominant : IsDominant (lineChartEmbedding K) := by
  let : IsOpenImmersion (lineChartEmbedding K) := lineChartEmbedding_isOpenImmersion K
  let : IrreducibleSpace (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_irreducible K
  exact ⟨IsOpenMap.denseRange_of_isPreirreducibleSpace _
    (lineChartEmbedding K).isOpenEmbedding.isOpenMap⟩

theorem three_point_rigidity (e : projectiveLine K ≅ projectiveLine K)
    (hK : e.hom ≫ NonzeroProjectiveLine.lineStructureMorphism K =
      NonzeroProjectiveLine.lineStructureMorphism K)
    (h0 : affinePoint K 0 ≫ e.hom = affinePoint K 0)
    (h1 : affinePoint K 1 ≫ e.hom = affinePoint K 1)
    (hinf : infinityPoint K ≫ e.hom = infinityPoint K) : e = Iso.refl _ := by
  have ha := PolynomialAutomorphism.eq_refl_of_eval_zero_one
    (spectrumAlgEquiv K (polynomialRestriction K e hinf)
      (polynomialRestriction_ground K e hinf hK))
    (restriction_eval K e hinf hK 0 h0) (restriction_eval K e hinf hK 1 h1)
  have hs : (polynomialRestriction K e hinf).hom = 𝟙 _ := by
    rw [← spectrumAlgEquiv_spec K _ (polynomialRestriction_ground K e hinf hK), ha]
    exact Spec.map_id _
  have hu : lineChartEmbedding K ≫ e.hom = lineChartEmbedding K ≫ 𝟙 _ := by
    rw [← polynomialRestriction_embedding K e hinf, hs, Category.id_comp, Category.comp_id]
  let : IsReduced (projectiveLine K) := ProjectiveLineGeometry.projectiveLine_reduced K
  let : IsProper (NonzeroProjectiveLine.lineStructureMorphism K) := lineStructure_proper K
  let : IsDominant (lineChartEmbedding K) := primary_dominant K
  apply Iso.ext
  exact ext_of_isDominant_of_isSeparated (NonzeroProjectiveLine.lineStructureMorphism K)
    (by change e.hom ≫ _ = 𝟙 _ ≫ _; simpa only [Category.id_comp] using hK) (lineChartEmbedding K) hu

theorem complex_three_point_rigidity (e : projectiveLine ℂ ≅ projectiveLine ℂ)
    (hK : e.hom ≫ NonzeroProjectiveLine.lineStructureMorphism ℂ =
      NonzeroProjectiveLine.lineStructureMorphism ℂ)
    (h0 : affinePoint ℂ 0 ≫ e.hom = affinePoint ℂ 0)
    (h1 : affinePoint ℂ 1 ≫ e.hom = affinePoint ℂ 1)
    (hinf : infinityPoint ℂ ≫ e.hom = infinityPoint ℂ) : e = Iso.refl _ :=
  three_point_rigidity ℂ e hK h0 h1 hinf
end WP.Geometry.ProjectiveLineRigidity
