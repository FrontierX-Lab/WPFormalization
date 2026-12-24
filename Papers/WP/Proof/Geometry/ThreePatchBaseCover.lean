import Papers.WP.Proof.Geometry.ActualFourMarkedSmoothParameterChanges

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped WP.Geometry.NonzeroProjectiveLine
namespace WP.Geometry.ThreePatchBase
open ProjectiveNodeComponents ProjectiveLineSpecialPoints
variable (K : Type) [Field K]

/-- The original D(T−1), with its original coordinate. -/
abbrev Patch := ProjectiveMarkedSmoothing.OpenBase K

/-- Three maps to the same already fixed Proj K[U,V]. Their coordinates are
T, S=1/T, and U=1−T, respectively. -/
def openPatch : Fin 3 → (Patch K ⟶ projectiveLine K) :=
  ![ProjectiveMarkedSmoothing.baseEmbedding K ≫ NonzeroProjectiveLine.linePolynomialChart K false,
    ProjectiveMarkedSmoothing.baseEmbedding K ≫ NonzeroProjectiveLine.linePolynomialChart K true,
    ProjectiveMarkedSmoothing.baseEmbedding K ≫ NonzeroProjectiveLine.linePolynomialChart K false ≫
      P1AffineSymmetries.reflection K]

def patch (i : Fin 3) : Spec (CommRingCat.of (OriginalMarkedCartier.markedBaseRing K)) ⟶
    projectiveLine K := (OriginalMarkedCartier.markedBaseIso K).inv ≫ openPatch K i

scoped instance originalBase_open :
    IsOpenImmersion (ProjectiveMarkedSmoothing.baseEmbedding K) := by
  change IsOpenImmersion (ProjectiveMarkedSmoothing.baseOpen K).ι
  infer_instance
open scoped WP.Geometry.ThreePatchBase

scoped instance openPatch_open (i : Fin 3) : IsOpenImmersion (openPatch K i) := by
  let : IsIso (P1AffineSymmetries.reflection K) := (P1AffineSymmetries.reflectionIso K).isIso_hom
  fin_cases i <;> dsimp [openPatch] <;> infer_instance
open scoped WP.Geometry.ThreePatchBase

scoped instance patch_open (i : Fin 3) : IsOpenImmersion (patch K i) := by
  dsimp only [patch]
  infer_instance

/-- The primary affine chart's exact whole-scheme open range. -/
theorem primary_range : (NonzeroProjectiveLine.linePolynomialChart K false).opensRange =
    lineZChart K := by
  change ((lineZChartIso K).inv ≫ (lineZChart K).ι).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso, Scheme.Opens.opensRange_ι]

/-- Localization charts and literal original open charts have the same open ranges. -/
theorem patch_range (i : Fin 3) : (patch K i).opensRange = (openPatch K i).opensRange :=
  Scheme.Hom.opensRange_comp_of_isIso _ _

/-- The two coordinate origins cannot vanish at one prime, over every field. -/
theorem polynomial_zero_one_cover (q : PrimeSpectrum (Polynomial K)) :
    q ∈ PrimeSpectrum.basicOpen (X - 1 : Polynomial K) ∨
      q ∈ PrimeSpectrum.basicOpen (X : Polynomial K) := by
  by_cases h : (X - 1 : Polynomial K) ∈ q.asIdeal
  · right
    intro hx
    apply q.isPrime.one_notMem
    have h1 := q.asIdeal.sub_mem hx h
    simpa only [sub_sub_cancel] using h1
  · exact Or.inl h

/-- The third chart is exactly the common nonzero affine locus in the fixed P¹. -/
theorem third_range : (openPatch K 2).opensRange = lineZChart K ⊓ infinityOpen K := by
  let f := Spec.map (CommRingCat.ofHom (P1AffineSymmetries.polynomialReflection K).toRingHom)
  have hff : f ≫ f = 𝟙 _ := by
    rw [← Spec.map_comp]
    have hr : (P1AffineSymmetries.polynomialReflection K).toRingHom.comp
        (P1AffineSymmetries.polynomialReflection K).toRingHom = RingHom.id _ := by
      apply Polynomial.ringHom_ext'
      · apply RingHom.ext
        intro c
        simp [P1AffineSymmetries.polynomialReflection]
      · simp [P1AffineSymmetries.polynomialReflection]
    change Spec.map (CommRingCat.ofHom ((P1AffineSymmetries.polynomialReflection K).toRingHom.comp
      (P1AffineSymmetries.polynomialReflection K).toRingHom)) = _
    rw [hr]
    exact Spec.map_id _
  have hfpre : f ⁻¹ᵁ ProjectiveMarkedSmoothing.baseOpen K =
      PrimeSpectrum.basicOpen (X : Polynomial K) := by
    erw [SpecMap_preimage_basicOpen]
    change PrimeSpectrum.basicOpen (P1AffineSymmetries.polynomialReflection K (X - 1)) = _
    have h : P1AffineSymmetries.polynomialReflection K (X - 1) = -X := by
      simp [P1AffineSymmetries.polynomialReflection]
    rw [h]
    ext q
    change (-(X : Polynomial K) ∉ q.asIdeal) ↔ X ∉ q.asIdeal
    rw [q.asIdeal.neg_mem_iff]
  let U : (Spec (CommRingCat.of (Polynomial K))).Opens := PrimeSpectrum.basicOpen (X : Polynomial K)
  have hi : f '' (ProjectiveMarkedSmoothing.baseOpen K : Set _) =
      (U : Set _) := by
    ext q
    constructor
    · rintro ⟨r, hr, rfl⟩
      have hf := congrArg (fun g : Spec (CommRingCat.of (Polynomial K)) ⟶
          Spec (CommRingCat.of (Polynomial K)) => g r) hff
      change f (f r) = r at hf
      change f r ∈ PrimeSpectrum.basicOpen (X : Polynomial K)
      rw [← hfpre]
      change f (f r) ∈ ProjectiveMarkedSmoothing.baseOpen K
      rw [hf]
      exact hr
    · intro hq
      refine ⟨f q, ?_, ?_⟩
      · change q ∈ f ⁻¹ᵁ ProjectiveMarkedSmoothing.baseOpen K
        rw [hfpre]
        exact hq
      · exact congrArg (fun g : Spec (CommRingCat.of (Polynomial K)) ⟶
          Spec (CommRingCat.of (Polynomial K)) => g q) hff
  let : IsOpenImmersion (lineChartEmbedding K) := lineChartEmbedding_isOpenImmersion K
  have hr : (openPatch K 2).opensRange = lineChartEmbedding K ''ᵁ U := by
    apply TopologicalSpace.Opens.ext
    change Set.range (openPatch K 2) = _
    change Set.range (fun q => (lineChartEmbedding K ≫
      P1AffineSymmetries.reflection K) (ProjectiveMarkedSmoothing.baseEmbedding K q)) = _
    rw [P1AffineSymmetries.primary_reflection]
    change Set.range (fun q => NonzeroProjectiveLine.linePolynomialChart K false
      (f (ProjectiveMarkedSmoothing.baseEmbedding K q))) = _
    change Set.range (lineChartEmbedding K ∘ f ∘
      ProjectiveMarkedSmoothing.baseEmbedding K) = _
    rw [Set.range_comp, Set.range_comp]
    have hb : Set.range (ProjectiveMarkedSmoothing.baseEmbedding K) =
        (ProjectiveMarkedSmoothing.baseOpen K : Set _) := Scheme.Opens.range_ι _
    rw [hb, hi]
    rfl
  rw [hr]
  change lineChartEmbedding K ''ᵁ PrimeSpectrum.basicOpen (X : Polynomial K) = _
  rw [← lineChart_preimage_infinityOpen, Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact congrArg (fun U => U ⊓ infinityOpen K) (primary_range K)

/-- A cover of every prime of the original projective line, with no rational-point restriction. -/
def openCover : (projectiveLine K).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 3) (fun _ => Patch K) (openPatch K) (by
    intro x
    obtain ⟨b, q, hq⟩ := (NonzeroProjectiveLine.lineTwoChartCover K).exists_eq x
    change Bool at b
    change PrimeSpectrum (Polynomial K) at q
    change NonzeroProjectiveLine.linePolynomialChart K b q = x at hq
    rcases polynomial_zero_one_cover K q with h | h
    · cases b
      · exact ⟨0, ⟨⟨q, h⟩, hq⟩⟩
      · exact ⟨1, ⟨⟨q, h⟩, hq⟩⟩
    · refine ⟨2, ?_⟩
      change x ∈ (openPatch K 2).opensRange
      rw [third_range]
      cases b
      · constructor
        · rw [← primary_range]
          exact ⟨q, hq⟩
        · have hi : NonzeroProjectiveLine.linePolynomialChart K false q ∈
              infinityOpen K := by
            change q ∈ lineChartEmbedding K ⁻¹ᵁ infinityOpen K
            rw [lineChart_preimage_infinityOpen]
            exact h
          exact hq ▸ hi
      · constructor
        · have hp : NonzeroProjectiveLine.linePolynomialChart K true q ∈
              lineZChart K := by
            change q ∈ ProjectiveLineInfinity.embedding K ⁻¹ᵁ lineZChart K
            rw [infinityChart_preimage_z]
            exact h
          exact hq ▸ hp
        · rw [← NonzeroProjectiveLine.linePolynomialChart_infinity_range]
          exact ⟨q, hq⟩) (by intro i; infer_instance)

/-- The requested affine-localization presentation of the same genuine cover. -/
def threePatchCover : (projectiveLine K).OpenCover :=
  Scheme.Cover.mkOfCovers (Fin 3)
    (fun _ => Spec (CommRingCat.of (OriginalMarkedCartier.markedBaseRing K))) (patch K) (by
      intro x
      obtain ⟨i, q, hq⟩ := (openCover K).exists_eq x
      change Fin 3 at i
      change ↥(Patch K) at q
      change openPatch K i q = x at hq
      refine ⟨i, ?_⟩
      change x ∈ (patch K i).opensRange
      rw [patch_range]
      exact ⟨q, hq⟩) (by intro i; infer_instance)

end WP.Geometry.ThreePatchBase
