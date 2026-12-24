import Papers.WP.Proof.Geometry.Node.ProjectiveBranchCover
import Papers.WP.Proof.Geometry.Node.ProjectiveIntersectionComparison
import Mathlib.RingTheory.MvPolynomial.Ideal

/-! The actual coordinate-exchange Proj automorphism and two genuine
polynomial affine charts cover the actual projective-line scheme. -/
noncomputable section
namespace WP.Geometry.ProjectiveBranchCover
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial ProjectiveNodeComponents
open scoped WP.Geometry.ProjectiveNode WP.Geometry.ProjectiveNodeComponents
open scoped WP.Geometry.NodeIntersection

variable (K : Type*) [CommRing K]

def flipPolynomial : LineAmbient K →ₐ[K] LineAmbient K :=
  MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)

theorem flipPolynomial_twice (p : LineAmbient K) :
    flipPolynomial K (flipPolynomial K p) = p := by
  have hh : (flipPolynomial K).comp (flipPolynomial K) = AlgHom.id K _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [flipPolynomial, Equiv.swap_apply_self]
  exact AlgHom.congr_fun hh p

def flipGraded : lineGrading K →+*ᵍ lineGrading K where
  __ := (flipPolynomial K).toRingHom
  map_mem {_i} {_p} hp := hp.rename_isHomogeneous

theorem flipGraded_twice (p : LineAmbient K) : flipGraded K (flipGraded K p) = p :=
  flipPolynomial_twice K p

theorem flip_relevant : HomogeneousIdeal.irrelevant (lineGrading K) ≤
    (HomogeneousIdeal.irrelevant (lineGrading K)).map (flipGraded K) :=
  SplitGradedProj.relevant _ _ (flipGraded_twice K)

def flipMorphism : projectiveLine K ⟶ projectiveLine K := Proj.map (flipGraded K) (flip_relevant K)

set_option backward.isDefEq.respectTransparency false in
theorem flipMorphism_twice : flipMorphism K ≫ flipMorphism K = 𝟙 (projectiveLine K) := by
  have hh : (flipGraded K).comp (flipGraded K) = GradedRingHom.id (lineGrading K) := by
    apply GradedRingHom.ext
    intro p
    exact flipGraded_twice K p
  rw [flipMorphism, ← Proj.map_comp]
  simpa only [hh] using (Proj.map_id (𝒜 := lineGrading K))

def flipIso : projectiveLine K ≅ projectiveLine K :=
  ⟨flipMorphism K, flipMorphism K, flipMorphism_twice K, flipMorphism_twice K⟩

theorem flip_preimage_z : flipMorphism K ⁻¹ᵁ lineZChart K =
    Proj.basicOpen (lineGrading K) (MvPolynomial.X 0) := by
  change Proj.map (flipGraded K) (flip_relevant K) ⁻¹ᵁ
    Proj.basicOpen (lineGrading K) (MvPolynomial.X 1) = _
  rw [Proj.map_preimage_basicOpen]
  apply congrArg (Proj.basicOpen (lineGrading K))
  simp [flipGraded, flipPolynomial]

private theorem positive_mem_variables (n : ℕ) (hn : 0 < n)
    (p : LineAmbient K) (hp : p.IsHomogeneous n) :
    p ∈ Ideal.span (Set.range (MvPolynomial.X : Fin 2 → LineAmbient K)) := by
  classical
  rw [← Set.image_univ]
  apply MvPolynomial.mem_ideal_span_X_image.mpr
  intro m hm
  have hdegree : ∑ i, m i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hp (MvPolynomial.mem_support_iff.mp hm)
  by_contra h
  push Not at h
  have hm0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
  simp only [hm0, Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero] at hdegree
  omega

theorem line_basicOpen_cover (p : projectiveLine K) :
    p ∈ Proj.basicOpen (lineGrading K) (MvPolynomial.X 0) ∨ p ∈ lineZChart K := by
  change MvPolynomial.X 0 ∉ p.asHomogeneousIdeal ∨ MvPolynomial.X 1 ∉ p.asHomogeneousIdeal
  by_contra h
  push Not at h
  apply p.not_irrelevant_le
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn a ha
  have hle : Ideal.span (Set.range (MvPolynomial.X : Fin 2 → LineAmbient K)) ≤
      p.asHomogeneousIdeal.toIdeal := by
    rw [Ideal.span_le]
    rintro a ⟨i, rfl⟩
    fin_cases i
    · exact h.1
    · exact h.2
  exact hle (positive_mem_variables K n hn a ha)

variable [IsDomain K]

def alternateChartEmbedding : Spec (CommRingCat.of (Polynomial K)) ⟶ projectiveLine K :=
  lineChartEmbedding K ≫ (flipIso K).hom

theorem alternateChart_open : IsOpenImmersion (alternateChartEmbedding K) := by
  dsimp only [alternateChartEmbedding]
  infer_instance

theorem line_affineChart_cover (p : projectiveLine K) :
    (∃ q, lineChartEmbedding K q = p) ∨ ∃ q, alternateChartEmbedding K q = p := by
  rcases line_basicOpen_cover K p with hp | hp
  · right
    have hfp : flipMorphism K p ∈ lineZChart K := by
      change p ∈ flipMorphism K ⁻¹ᵁ lineZChart K
      rw [flip_preimage_z]
      exact hp
    change flipMorphism K p ∈ (lineZChart K : Set (projectiveLine K)) at hfp
    rw [← NodeIntersection.lineChartEmbedding_range] at hfp
    obtain ⟨q, hq⟩ := hfp
    refine ⟨q, ?_⟩
    change flipMorphism K (lineChartEmbedding K q) = p
    rw [hq]
    have h := congrArg (fun f : projectiveLine K ⟶ projectiveLine K => f p) (flipMorphism_twice K)
    exact h
  · left
    change p ∈ (lineZChart K : Set (projectiveLine K)) at hp
    rwa [← NodeIntersection.lineChartEmbedding_range] at hp

end WP.Geometry.ProjectiveBranchCover
