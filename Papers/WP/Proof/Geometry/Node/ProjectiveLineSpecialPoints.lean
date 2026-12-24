import Papers.WP.Proof.Geometry.Node.ProjectiveLineInfinityChart
import Papers.WP.Proof.Geometry.Node.ProjectiveNodeIntersection

/-! Actual 0,1,∞ points on the fixed Proj K[Fin 2] scheme, with distinct images. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Geometry.ProjectiveLineSpecialPoints
open Polynomial AlgebraicGeometry CategoryTheory HomogeneousLocalization
open ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
variable (K : Type*) [Field K]

def affinePoint (a : K) : Spec (CommRingCat.of K) ⟶ projectiveLine K :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval a : Polynomial K →ₐ[K] K).toRingHom) ≫
    lineChartEmbedding K

def infinityPoint : Spec (CommRingCat.of K) ⟶ projectiveLine K :=
  Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom) ≫
    ProjectiveLineInfinity.embedding K

def infinityOpen : (projectiveLine K).Opens :=
  Proj.basicOpen (lineGrading K) (MvPolynomial.X 0)

theorem lineChart_preimage_infinityOpen : lineChartEmbedding K ⁻¹ᵁ infinityOpen K =
    PrimeSpectrum.basicOpen (X : Polynomial K) := by
  change (Spec.map (CommRingCat.ofHom (lineChartEquiv K).toRingHom) ≫
    Proj.awayι _ _ _ _) ⁻¹ᵁ Proj.basicOpen _ _ = _
  erw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen
    (𝒜 := lineGrading K) (f_deg := lineZDegree K) (hm := Nat.zero_lt_one)
    (g_deg := ProjectiveLineInfinity.degree K) Nat.zero_lt_one, SpecMap_preimage_basicOpen]
  congr 1
  have h : Away.isLocalizationElem (lineZDegree K) (ProjectiveLineInfinity.degree K) =
      lineCoordinate K := by
    apply HomogeneousLocalization.val_injective
    simp [Away.isLocalizationElem, lineCoordinate, Away.val_mk]
  change lineChartEquiv K _ = X
  rw [h]
  exact lineChartEvaluation_coordinate K

theorem infinityChart_preimage_z : ProjectiveLineInfinity.embedding K ⁻¹ᵁ lineZChart K =
    PrimeSpectrum.basicOpen (X : Polynomial K) := by
  change (Spec.map (CommRingCat.ofHom (ProjectiveLineInfinity.polynomialEquiv K).toRingHom) ≫
    Proj.awayι _ _ _ _) ⁻¹ᵁ Proj.basicOpen _ _ = _
  erw [Scheme.Hom.comp_preimage, Proj.awayι_preimage_basicOpen
    (𝒜 := lineGrading K) (f_deg := ProjectiveLineInfinity.degree K) (hm := Nat.zero_lt_one)
    (g_deg := lineZDegree K) Nat.zero_lt_one, SpecMap_preimage_basicOpen]
  congr 1
  have h : Away.isLocalizationElem (ProjectiveLineInfinity.degree K) (lineZDegree K) =
      ProjectiveLineInfinity.coordinate K := by
    apply HomogeneousLocalization.val_injective
    simp [Away.isLocalizationElem, ProjectiveLineInfinity.coordinate, Away.val_mk]
  change ProjectiveLineInfinity.polynomialEquiv K _ = X
  rw [h, ProjectiveLineInfinity.polynomialEquiv_coordinate]

theorem affinePoint_preimage_infinityOpen (a : K) : affinePoint K a ⁻¹ᵁ infinityOpen K =
    PrimeSpectrum.basicOpen a := by
  erw [affinePoint, Scheme.Hom.comp_preimage, lineChart_preimage_infinityOpen,
    SpecMap_preimage_basicOpen]
  congr 1
  exact Polynomial.aeval_X _

theorem affinePoint_preimage_z (a : K) : affinePoint K a ⁻¹ᵁ lineZChart K = ⊤ := by
  change (Spec.map _ ≫ (lineZChartIso K).inv ≫ (lineZChart K).ι) ⁻¹ᵁ lineZChart K = _
  rw [Scheme.Hom.comp_preimage, Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self,
    Scheme.Hom.preimage_top, Scheme.Hom.preimage_top]

theorem infinityPoint_preimage_z : infinityPoint K ⁻¹ᵁ lineZChart K = ⊥ := by
  erw [infinityPoint, Scheme.Hom.comp_preimage, infinityChart_preimage_z,
    SpecMap_preimage_basicOpen]
  change PrimeSpectrum.basicOpen (Polynomial.aeval (0 : K) X) = _
  rw [Polynomial.aeval_X, PrimeSpectrum.basicOpen_zero]

theorem affineZero_eq_origin : affinePoint K 0 = NodeIntersection.projectiveOrigin K := by
  have h : (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom =
      (NodeAlgebra.atOrigin K).toRingHom := by
    apply Polynomial.ringHom_ext'
    · apply RingHom.ext
      intro a
      simp [NodeAlgebra.atOrigin]
    · simp [NodeAlgebra.atOrigin]
  change Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : K) : Polynomial K →ₐ[K] K).toRingHom) ≫ _ =
    Spec.map (CommRingCat.ofHom (NodeAlgebra.atOrigin K).toRingHom) ≫ _
  rw [h]

private theorem separated {A B Z : Scheme} (f : A ⟶ Z) (g : B ⟶ Z)
    (U : Z.Opens) (hf : f ⁻¹ᵁ U = ⊤) (hg : g ⁻¹ᵁ U = ⊥) :
    Disjoint (Set.range f) (Set.range g) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x, rfl⟩ ⟨y, hy⟩
  have hx : f x ∈ U := by change x ∈ f ⁻¹ᵁ U; rw [hf]; trivial
  have hn : ¬g y ∈ U := by change y ∉ g ⁻¹ᵁ U; rw [hg]; simp
  apply hn
  rw [hy]
  exact hx

theorem zero_one_disjoint : Disjoint (Set.range (affinePoint K 0)) (Set.range (affinePoint K 1)) := by
  apply Disjoint.symm
  apply separated _ _ (infinityOpen K)
  · exact (affinePoint_preimage_infinityOpen K 1).trans PrimeSpectrum.basicOpen_one
  · exact (affinePoint_preimage_infinityOpen K 0).trans PrimeSpectrum.basicOpen_zero

theorem affine_infinity_disjoint (a : K) :
    Disjoint (Set.range (affinePoint K a)) (Set.range (infinityPoint K)) :=
  separated _ _ (lineZChart K) (affinePoint_preimage_z K a) (infinityPoint_preimage_z K)

def specialPoint : Fin 3 → (Spec (CommRingCat.of K) ⟶ projectiveLine K) :=
  ![affinePoint K 0, affinePoint K 1, infinityPoint K]

theorem specialPoints_pairwise_disjoint : Pairwise fun i j : Fin 3 =>
    Disjoint (Set.range (specialPoint K i)) (Set.range (specialPoint K j)) := by
  intro i j hij
  fin_cases i
  · fin_cases j
    · exact (hij rfl).elim
    · exact zero_one_disjoint K
    · exact affine_infinity_disjoint K 0
  · fin_cases j
    · exact (zero_one_disjoint K).symm
    · exact (hij rfl).elim
    · exact affine_infinity_disjoint K 1
  · fin_cases j
    · exact (affine_infinity_disjoint K 0).symm
    · exact (affine_infinity_disjoint K 1).symm
    · exact (hij rfl).elim

end WP.Geometry.ProjectiveLineSpecialPoints
