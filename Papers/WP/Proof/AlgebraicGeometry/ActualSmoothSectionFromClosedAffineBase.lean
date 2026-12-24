import Papers.WP.Proof.AlgebraicGeometry.StableOpenCoverLocalProperties

/-! Lifting the actual section into its smooth locus from the closed points of the original affine base. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1050000

open AlgebraicGeometry CategoryTheory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

/-- If the original section is smooth at the closed points of every affine
base chart, the section factors through the actual smooth locus. -/
def actualSmoothSectionNeighbourhood_of_closedAffineBase
    {E X : Scheme.{0}} (f : E ⟶ X) [LocallyOfFinitePresentation f] (s : X ⟶ E)
    (H : ∀ {R : CommRingCat.{0}} (v : Spec R ⟶ X) [IsOpenImmersion v] (x : Spec R),
      x.asIdeal.IsMaximal → s (v x) ∈ f.smoothLocus) : SmoothSectionNeighbourhood f s := by
  let U := f.smoothLocus
  have hRange : Set.range s ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens))
      (show x ∈ (⊤ : X.Opens) from trivial)
    let v := hV.fromSpec
    let y := hV.isoSpec.hom ⟨x, hx⟩
    have hxy : v y = x := by
      change (hV.isoSpec.hom ≫ hV.fromSpec) ⟨x, hx⟩ = _
      rw [hV.isoSpec_hom_fromSpec]
      rfl
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal y.asIdeal y.isPrime.ne_top
    let m : Spec Γ(X, V) := ⟨M, hM.isPrime⟩
    have hSpec : y ⤳ m := (PrimeSpectrum.le_iff_specializes y m).mp hle
    have h := (hSpec.map (v ≫ s).continuous).mem_open U.isOpen (H v m hM)
    exact ⟨⟨s x, hxy ▸ h⟩, rfl⟩
  let j := IsOpenImmersion.lift U.ι s hRange
  exact {
    U := U
    j := U.ι
    sectionLift := j
    factor := IsOpenImmersion.lift_fac U.ι s hRange
    smooth := smoothLocus_openRestriction_smooth f }

end WP.AlgebraicGeometry.MarkedCurves
