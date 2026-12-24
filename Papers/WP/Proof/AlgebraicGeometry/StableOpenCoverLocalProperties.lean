import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverGluedCurve
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The actual geometric field point and the smooth locus of a family
can be read using its original open-cover charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X S : Scheme.{0}}

/-- Every field-valued point of a scheme factors through a member of its
actual open cover. The factorization is an equality of scheme maps. -/
theorem fieldMap_factors_openCover (𝒰 : S.OpenCover) (K : Type) [Field K]
    (y : Spec (CommRingCat.of K) ⟶ S) : ∃ (i : 𝒰.I₀) (v : Spec (CommRingCat.of K) ⟶ 𝒰.X i),
      v ≫ 𝒰.f i = y := by
  obtain ⟨i,z,hz⟩ := 𝒰.exists_eq (y default)
  have hr : Set.range y ⊆ Set.range (𝒰.f i) := by
    rintro _ ⟨x,rfl⟩
    have hx : x = default := Subsingleton.elim _ _
    exact ⟨z,hz.trans (congrArg y hx.symm)⟩
  exact ⟨i, IsOpenImmersion.lift (𝒰.f i) y hr, IsOpenImmersion.lift_fac _ _ _⟩

/-- Local morphism properties descend across genuine Cartesian charts of a
target open cover. The local maps may use their given total schemes. -/
theorem localProperty_of_cartesian_openCover {P : MorphismProperty Scheme.{0}}
    [IsZariskiLocalAtTarget P] (𝒰 : S.OpenCover) (p : X ⟶ S)
    {Y : 𝒰.I₀ → Scheme.{0}} (q : ∀ i, Y i ⟶ 𝒰.X i) (j : ∀ i, Y i ⟶ X)
    (hPullback : ∀ i, IsPullback (j i) (q i) p (𝒰.f i)) (h : ∀ i, P (q i)) : P p := by
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := P) 𝒰).mpr
  intro i
  exact (P.arrow_mk_iso_iff (Arrow.isoMk (hPullback i).isoPullback (Iso.refl _) (by
    change (hPullback i).isoPullback.hom ≫ pullback.snd p (𝒰.f i) = q i ≫ 𝟙 _
    rw [Category.comp_id, (hPullback i).isoPullback_hom_snd]))).mp (h i)

private theorem openImmersion_lies_in_smoothLocus {Y : Scheme.{0}}
    (p : X ⟶ S) [LocallyOfFinitePresentation p] (j : Y ⟶ X)
    [IsOpenImmersion j] [Smooth (j ≫ p)] (y : Y) : j y ∈ p.smoothLocus := by
  change y ∈ j ⁻¹ᵁ p.smoothLocus
  rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.smoothLocus_eq_top]
  exact Set.mem_univ y

/-- The canonical open smooth locus contains every point of each smooth
open subchart and is itself smooth over the original base. -/
theorem smoothLocus_openRestriction_smooth (p : X ⟶ S) [LocallyOfFinitePresentation p] :
    Smooth (p.smoothLocus.ι ≫ p) := by
  apply Scheme.Hom.smoothLocus_eq_top_iff.mp
  rw [← Scheme.Hom.preimage_smoothLocus_eq]
  apply top_unique
  intro x _
  exact x.property

/-- Smooth marked local lifts over a jointly surjective base cover yield a
single global marked lift into the canonical smooth locus. -/
def smoothSectionNeighbourhood_of_openCover
    (p : X ⟶ S) [LocallyOfFinitePresentation p] (s : S ⟶ X)
    (𝒰 : S.OpenCover)
    (Y : 𝒰.I₀ → Scheme.{0}) (v : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (v i)]
    (l : ∀ i, 𝒰.X i ⟶ Y i) (hFactor : ∀ i, l i ≫ v i = 𝒰.f i ≫ s)
    (hSmooth : ∀ i, Smooth (v i ≫ p)) :
    WP.Geometry.Prestable.SmoothSectionNeighbourhood p s := by
  let U := p.smoothLocus
  have hRange : Set.range s ⊆ Set.range U.ι := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨i,y,rfl⟩ := 𝒰.exists_eq x
    have eq := congrArg (fun f : 𝒰.X i ⟶ X => f y) (hFactor i)
    simp only [Scheme.Hom.comp_apply] at eq
    let : Smooth (v i ≫ p) := hSmooth i
    exact ⟨⟨s (𝒰.f i y), eq ▸ openImmersion_lies_in_smoothLocus p (v i) (l i y)⟩,rfl⟩
  exact {
    U := U
    j := U.ι
    sectionLift := IsOpenImmersion.lift U.ι s hRange
    factor := IsOpenImmersion.lift_fac _ _ _
    smooth := smoothLocus_openRestriction_smooth p
  }

end WP.AlgebraicGeometry.MarkedCurves
