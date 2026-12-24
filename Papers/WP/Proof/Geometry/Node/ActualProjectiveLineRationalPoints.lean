import Papers.WP.Proof.Geometry.Node.NonzeroProjectiveLineIso
import Papers.WP.Proof.Geometry.ActualConicComponentSpecialPoints

/-! A field-valued point of the original projective line is its genuine
affine evaluation or its actual point at infinity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory Polynomial
open WP.Geometry WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveLineSpecialPoints WP.Geometry.ComponentStability
open scoped WP.Geometry.NonzeroProjectiveLine

namespace WP.Geometry.ProjectiveLineSpecialPoints

variable (K : Type) [Field K]

private theorem fieldPoint_eval_of_in_polynomialChart
    (p : Spec (CommRingCat.of K) ⟶ projectiveLine K)
    (hK : p ≫ lineStructureMorphism K = 𝟙 _)
    (b : Bool) (hp : p (groundPoint K) ∈ Set.range (linePolynomialChart K b)) :
    ∃ a : K, p = Spec.map (CommRingCat.ofHom (Polynomial.aeval a).toRingHom) ≫
      linePolynomialChart K b := by
  have h : Set.range p ⊆ Set.range (linePolynomialChart K b) := by
    rintro _ ⟨x,rfl⟩
    rwa [Subsingleton.elim x (groundPoint K)]
  let v := IsOpenImmersion.lift (linePolynomialChart K b) p h
  have hv : v ≫ linePolynomialChart K b = p := IsOpenImmersion.lift_fac _ _ _
  have hGround :
      v ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Polynomial K))) = 𝟙 _ := by
    rw [← linePolynomialChart_ground, ← Category.assoc, hv, hK]
  let φ := (Spec.preimage v).hom
  have hφ : φ = (Polynomial.aeval (φ Polynomial.X)).toRingHom := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro c
      have hc := congrArg
        (fun f : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of K) => (Spec.preimage f).hom c)
        hGround
      simp only [Spec.preimage_comp, Spec.preimage_map, Spec.preimage_id] at hc
      change φ (algebraMap K (Polynomial K) c) = c at hc
      change φ (Polynomial.C c) = Polynomial.aeval (φ Polynomial.X) (Polynomial.C c)
      rw [Polynomial.aeval_C]
      exact hc
    · simp
  refine ⟨φ Polynomial.X, ?_⟩
  rw [← hφ]
  exact hv.symm.trans (congrArg (· ≫ linePolynomialChart K b) (Spec.map_preimage v).symm)

/-- The two genuine open charts jointly contain each field-valued point,
and the morphism is polynomial evaluation within a chosen chart. -/
theorem fieldPoint_polynomialChart_eval
    (p : Spec (CommRingCat.of K) ⟶ projectiveLine K)
    (hK : p ≫ lineStructureMorphism K = 𝟙 _) :
    ∃ (b : Bool) (a : K),
      p = Spec.map (CommRingCat.ofHom (Polynomial.aeval a).toRingHom) ≫
        linePolynomialChart K b := by
  rcases ProjectiveBranchCover.line_affineChart_cover K (p (groundPoint K)) with hp | hp
  · exact ⟨false,fieldPoint_eval_of_in_polynomialChart K p hK false hp⟩
  · have hTrue : p (groundPoint K) ∈ Set.range (linePolynomialChart K true) := by
      change p (groundPoint K) ∈ Set.range (ProjectiveLineInfinity.embedding K)
      rw [ProjectiveLineInfinity.embedding_eq_alternate]
      exact hp
    exact ⟨true,fieldPoint_eval_of_in_polynomialChart K p hK true hTrue⟩

/-- Classification of the actual original rational-point morphisms,
with the original coefficient field held fixed. -/
theorem fieldPoint_eq_affine_or_infinity
    (p : Spec (CommRingCat.of K) ⟶ projectiveLine K)
    (hK : p ≫ lineStructureMorphism K = 𝟙 _) :
    (∃ a : K, p = affinePoint K a) ∨ p = infinityPoint K := by
  obtain ⟨b,a,hp⟩ := fieldPoint_polynomialChart_eval K p hK
  cases b
  · exact Or.inl ⟨a,hp⟩
  · change p = Spec.map (CommRingCat.ofHom (Polynomial.aeval a).toRingHom) ≫
        ProjectiveLineInfinity.embedding K at hp
    by_cases ha : a = 0
    · subst a
      exact Or.inr hp
    · have hZ : groundPoint K ∈ p ⁻¹ᵁ lineZChart K := by
        erw [hp, Scheme.Hom.comp_preimage, infinityChart_preimage_z, SpecMap_preimage_basicOpen]
        change (Polynomial.aeval a) Polynomial.X ∉ (⊥ : Ideal K)
        simpa only [Polynomial.aeval_X, Ideal.mem_bot] using ha
      have hRange : p (groundPoint K) ∈ Set.range (linePolynomialChart K false) := by
        change p (groundPoint K) ∈ Set.range (lineChartEmbedding K)
        rw [NodeIntersection.lineChartEmbedding_range K]
        exact hZ
      exact Or.inl (fieldPoint_eval_of_in_polynomialChart K p hK false hRange)

end WP.Geometry.ProjectiveLineSpecialPoints
