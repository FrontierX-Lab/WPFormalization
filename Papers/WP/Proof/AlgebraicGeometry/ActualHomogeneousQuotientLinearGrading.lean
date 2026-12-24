import Papers.WP.Proof.AlgebraicGeometry.ActualHomogeneousIdealQuotientGrading
import Papers.WP.Proof.AlgebraicGeometry.ActualProjSurjectiveGradedClosedImmersion
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! The original homogeneous quotient grading, retaining its scalar action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory

namespace WP.AlgebraicGeometry

universe u

variable {K : Type*} {A : Type u} [Field K] [CommRing A] [Algebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedRing 𝒜] (I : HomogeneousIdeal 𝒜)

/-- The original additive quotient piece acquires the scalar action
induced by the quotient (K)-algebra. -/
def actualHomogeneousQuotientLinearGrade (d : ℕ) : Submodule K (A ⧸ I.toIdeal) where
  __ := (actualHomogeneousQuotientGrade 𝒜 I d).toAddSubmonoid
  smul_mem' k _ hx := by
    obtain ⟨a, ha, rfl⟩ := hx
    exact ⟨k • a, (𝒜 d).smul_mem k ha, (Ideal.Quotient.mkₐ K I.toIdeal).toLinearMap.map_smul k a⟩

private theorem coeAddMonoidHom_linearQuotientGrade :
    DirectSum.coeAddMonoidHom (actualHomogeneousQuotientLinearGrade 𝒜 I) =
      DirectSum.coeAddMonoidHom (actualHomogeneousQuotientGrade 𝒜 I) := by
  apply DirectSum.addHom_ext
  intro i x
  change DirectSum.coeAddMonoidHom (actualHomogeneousQuotientLinearGrade 𝒜 I)
      (DirectSum.of (fun j => ↥(actualHomogeneousQuotientLinearGrade 𝒜 I j)) i x) =
    DirectSum.coeAddMonoidHom (actualHomogeneousQuotientGrade 𝒜 I)
      (DirectSum.of (fun j => ↥(actualHomogeneousQuotientGrade 𝒜 I j)) i x)
  simp only [DirectSum.coeAddMonoidHom_of]

instance : GradedRing (actualHomogeneousQuotientLinearGrade 𝒜 I) where
  one_mem := SetLike.one_mem_graded (actualHomogeneousQuotientGrade 𝒜 I)
  mul_mem := fun _ _ _ _ ha hb => SetLike.mul_mem_graded
    (A := actualHomogeneousQuotientGrade 𝒜 I) ha hb
  __ := (show DirectSum.IsInternal (actualHomogeneousQuotientLinearGrade 𝒜 I) from by
    unfold DirectSum.IsInternal
    rw [coeAddMonoidHom_linearQuotientGrade]
    exact DirectSum.Decomposition.isInternal (actualHomogeneousQuotientGrade 𝒜 I)
    ).chooseDecomposition

/-- The original algebra quotient map with its (K)-linear grading. -/
def actualHomogeneousQuotientLinearMk :
    𝒜 →+*ᵍ actualHomogeneousQuotientLinearGrade 𝒜 I where
  __ := Ideal.Quotient.mk I.toIdeal
  map_mem := fun ha => ⟨_, ha, rfl⟩

private def gradeToLinear :
    actualHomogeneousQuotientGrade 𝒜 I →+*ᵍ actualHomogeneousQuotientLinearGrade 𝒜 I where
  __ := RingHom.id _
  map_mem := fun hx => hx

private def linearToGrade :
    actualHomogeneousQuotientLinearGrade 𝒜 I →+*ᵍ actualHomogeneousQuotientGrade 𝒜 I where
  __ := RingHom.id _
  map_mem := fun hx => hx

private theorem gradeToLinear_surjective : Function.Surjective (gradeToLinear 𝒜 I) :=
  fun x => ⟨x, rfl⟩

private theorem linearToGrade_surjective : Function.Surjective (linearToGrade 𝒜 I) :=
  fun x => ⟨x, rfl⟩

section ProjAbstraction

variable {R S T σ τ ω : Type u} [CommRing R] [CommRing S] [CommRing T]
    [SetLike σ R] [AddSubgroupClass σ R] [SetLike τ S] [AddSubgroupClass τ S]
    [SetLike ω T] [AddSubgroupClass ω T]
    {ℛ : ℕ → σ} {𝒮 : ℕ → τ} {𝒯 : ℕ → ω}
    [GradedRing ℛ] [GradedRing 𝒮] [GradedRing 𝒯]

private theorem projSurjective_congr {f g : ℛ →+*ᵍ 𝒮} {hf : Function.Surjective f}
    {hg : Function.Surjective g} (h : f = g) :
    actualProjMapOfSurjective f hf = actualProjMapOfSurjective g hg := by
  subst g
  rfl

private theorem projSurjective_comp
    (f : ℛ →+*ᵍ 𝒮) (g : 𝒮 →+*ᵍ 𝒯) (hf : Function.Surjective f)
    (hg : Function.Surjective g) :
    actualProjMapOfSurjective (g.comp f) (hg.comp hf) =
      actualProjMapOfSurjective g hg ≫ actualProjMapOfSurjective f hf := by
  unfold actualProjMapOfSurjective
  exact Proj.map_comp f g _ _

private theorem projSurjective_id (hf : Function.Surjective (GradedRingHom.id ℛ)) :
    actualProjMapOfSurjective (GradedRingHom.id ℛ) hf = 𝟙 (Proj ℛ) :=
  Proj.map_id

end ProjAbstraction

/-- Adding scalar closure to the same graded pieces gives an isomorphism
of the original Proj schemes induced by the two identity ring maps. -/
def actualHomogeneousQuotientLinearProjIso :
    Proj (actualHomogeneousQuotientLinearGrade 𝒜 I) ≅
      Proj (actualHomogeneousQuotientGrade 𝒜 I) where
  hom := actualProjMapOfSurjective (gradeToLinear 𝒜 I) (gradeToLinear_surjective 𝒜 I)
  inv := actualProjMapOfSurjective (linearToGrade 𝒜 I) (linearToGrade_surjective 𝒜 I)
  hom_inv_id := by
    rw [← projSurjective_comp (linearToGrade 𝒜 I) (gradeToLinear 𝒜 I)
      (linearToGrade_surjective 𝒜 I) (gradeToLinear_surjective 𝒜 I)]
    exact (projSurjective_congr (g := GradedRingHom.id _) (hg := fun x => ⟨x, rfl⟩)
      (GradedRingHom.ext fun _ => rfl)).trans (projSurjective_id _)
  inv_hom_id := by
    rw [← projSurjective_comp (gradeToLinear 𝒜 I) (linearToGrade 𝒜 I)
      (gradeToLinear_surjective 𝒜 I) (linearToGrade_surjective 𝒜 I)]
    exact (projSurjective_congr (g := GradedRingHom.id _) (hg := fun x => ⟨x, rfl⟩)
      (GradedRingHom.ext fun _ => rfl)).trans (projSurjective_id _)

/-- The two presentations agree over the original Proj, through the
same quotient map on coordinate rings. -/
theorem actualHomogeneousQuotientLinearProjIso_hom_comp :
    (actualHomogeneousQuotientLinearProjIso 𝒜 I).hom ≫
        actualProjMapOfSurjective (actualHomogeneousQuotientMk 𝒜 I) Ideal.Quotient.mk_surjective =
      actualProjMapOfSurjective (actualHomogeneousQuotientLinearMk 𝒜 I)
        Ideal.Quotient.mk_surjective := by
  change actualProjMapOfSurjective (gradeToLinear 𝒜 I) (gradeToLinear_surjective 𝒜 I) ≫ _ = _
  rw [← projSurjective_comp (actualHomogeneousQuotientMk 𝒜 I) (gradeToLinear 𝒜 I)
    Ideal.Quotient.mk_surjective (gradeToLinear_surjective 𝒜 I)]
  exact projSurjective_congr (GradedRingHom.ext fun _ => rfl)

end WP.AlgebraicGeometry
