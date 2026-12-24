import Papers.WP.Proof.Geometry.Node.NonzeroProjectiveLineIso
import Papers.WP.Proof.Geometry.Node.ProjectiveLineSpecialPoints
import Mathlib.RingTheory.Polynomial.Ideal

/-! The actual infinity section is exactly the complement of the primary affine chart.
A scheme automorphism fixing this section restricts to the actual polynomial spectrum. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveLineRigidity
open AlgebraicGeometry CategoryTheory Polynomial
open ProjectiveNodeComponents ProjectiveLineSpecialPoints
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

theorem infinity_range : Set.range (infinityPoint K) = (lineZChart K : Set _)ᶜ := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩ hz
    have h : z ∈ infinityPoint K ⁻¹ᵁ lineZChart K := hz
    rw [infinityPoint_preimage_z] at h
    exact h
  · intro p hp
    have hi : p ∈ infinityOpen K := by
      rcases ProjectiveBranchCover.line_basicOpen_cover K p with h | h
      · exact h
      · exact (hp h).elim
    rw [← NonzeroProjectiveLine.linePolynomialChart_infinity_range K] at hi
    obtain ⟨q, hq⟩ := hi
    change ProjectiveLineInfinity.embedding K q = p at hq
    have hx : (X : Polynomial K) ∈ q.asIdeal := by
      have hn : q ∉ ProjectiveLineInfinity.embedding K ⁻¹ᵁ lineZChart K := by
        intro h
        exact hp (hq ▸ h)
      rw [infinityChart_preimage_z] at hn
      exact Classical.not_not.mp hn
    have hr : q ∈ Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (0 : K))) := by
      rw [range_comap_of_surjective K _ (Polynomial.eval_surjective 0),
        Polynomial.ker_evalRingHom]
      change Ideal.span {X - C (0 : K)} ≤ q.asIdeal
      apply Ideal.span_le.mpr
      simpa using hx
    obtain ⟨z, hz⟩ := hr
    refine ⟨z, ?_⟩
    change ProjectiveLineInfinity.embedding K
      (PrimeSpectrum.comap (Polynomial.aeval (0 : K)).toRingHom z) = p
    have heval : (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom =
        Polynomial.evalRingHom 0 := Polynomial.coe_aeval_eq_evalRingHom 0
    exact (congrArg (fun f : Polynomial K →+* K =>
      ProjectiveLineInfinity.embedding K (PrimeSpectrum.comap f z)) heval).trans
      ((congrArg (ProjectiveLineInfinity.embedding K) hz).trans hq)

theorem fixed_infinity_preimage (e : projectiveLine K ≅ projectiveLine K)
    (hinf : infinityPoint K ≫ e.hom = infinityPoint K) :
    e.hom ⁻¹ᵁ lineZChart K = lineZChart K := by
  have hr : e.hom ⁻¹' Set.range (infinityPoint K) = Set.range (infinityPoint K) := by
    apply Set.ext
    intro p
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, e.hom.homeomorph.injective ?_⟩
      have hez := congrArg (fun f : Spec (CommRingCat.of K) ⟶ projectiveLine K => f z) hinf
      exact hez.trans hz
    · rintro ⟨z, rfl⟩
      exact ⟨z, (congrArg (fun f : Spec (CommRingCat.of K) ⟶ projectiveLine K => f z) hinf).symm⟩
  apply TopologicalSpace.Opens.ext
  change e.hom ⁻¹' (lineZChart K : Set _) = (lineZChart K : Set _)
  have h := congrArg (fun S : Set (projectiveLine K) => Sᶜ) hr
  simpa only [infinity_range, Set.preimage_compl, compl_compl] using h

def polynomialRestriction (e : projectiveLine K ≅ projectiveLine K)
    (hinf : infinityPoint K ≫ e.hom = infinityPoint K) :
    Spec (CommRingCat.of (Polynomial K)) ≅ Spec (CommRingCat.of (Polynomial K)) :=
  (lineZChartIso K).symm ≪≫
    (projectiveLine K).isoOfEq (fixed_infinity_preimage K e hinf).symm ≪≫
    e.hom.preimageIso (lineZChart K) ≪≫ lineZChartIso K

@[reassoc]
theorem polynomialRestriction_embedding (e : projectiveLine K ≅ projectiveLine K)
    (hinf : infinityPoint K ≫ e.hom = infinityPoint K) :
    (polynomialRestriction K e hinf).hom ≫ lineChartEmbedding K =
      lineChartEmbedding K ≫ e.hom := by
  simp only [polynomialRestriction, Iso.trans_hom, Iso.symm_hom, lineChartEmbedding,
    Category.assoc, Iso.hom_inv_id_assoc, Scheme.Hom.preimageIso_hom_ι,
    Scheme.isoOfEq_hom_ι_assoc]

@[reassoc]
theorem polynomialRestriction_ground (e : projectiveLine K ≅ projectiveLine K)
    (hinf : infinityPoint K ≫ e.hom = infinityPoint K)
    (hK : e.hom ≫ NonzeroProjectiveLine.lineStructureMorphism K =
      NonzeroProjectiveLine.lineStructureMorphism K) :
    (polynomialRestriction K e hinf).hom ≫
        Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) =
      Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) := by
  have hg := NonzeroProjectiveLine.linePolynomialChart_ground K false
  change lineChartEmbedding K ≫ NonzeroProjectiveLine.lineStructureMorphism K = _ at hg
  change lineChartEmbedding K ≫ NonzeroProjectiveLine.lineStructureMorphism K =
    Spec.map (CommRingCat.ofHom (Polynomial.C : K →+* Polynomial K)) at hg
  rw [← hg, polynomialRestriction_embedding_assoc, hK]
end WP.Geometry.ProjectiveLineRigidity
