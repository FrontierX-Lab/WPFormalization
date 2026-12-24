import Papers.WP.Proof.AlgebraicGeometry.ActualStableNodalChartCoefficientCover
import Papers.WP.Proof.AlgebraicGeometry.FiniteCoefficientSmoothAffineModels

/-! Smooth curve chart domains admit actual standard-smooth affine models
of relative dimension one at a finite coefficient stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable (K R : Type) [Field K] [CommRing R] [Algebra K R]
  {Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of R))

/-- An original affine open of the smooth chart and the exact standard
smooth model of its structural map over a finite coefficient stage. -/
structure ActualSmoothAffineCoefficientNeighbourhood (z : Z) where
  ring : CommRingCat.{0}
  intoOriginal : Spec ring ⟶ Z
  open_intoOriginal : IsOpenImmersion intoOriginal
  point : Spec ring
  point_eq : intoOriginal point = z
  stage : Finset R
  coefficients : Type
  [coeffRing : CommRing coefficients]
  [coeffAlgebra : Algebra (affineFiniteCoefficientAlgebra K R stage) coefficients]
  standardSmooth : Algebra.IsStandardSmoothOfRelativeDimension 1
    (affineFiniteCoefficientAlgebra K R stage) coefficients
  scalarIso :
    let _ : Algebra R ring := (Spec.preimage (intoOriginal ≫ p)).hom.toAlgebra
    R ⊗[affineFiniteCoefficientAlgebra K R stage] coefficients ≃ₐ[R] ring

set_option maxHeartbeats 1050000 in
-- The localization retains both actual structure maps through the inverse Spec equivalence.
/-- Around an original point of a smooth relative curve, localize on an
actual affine open and descend the standard smooth dimension-one equations. -/
theorem exists_actualSmoothAffineCoefficientNeighbourhood [SmoothOfRelativeDimension 1 p]
    (z : Z) :
    Nonempty (ActualSmoothAffineCoefficientNeighbourhood K R p z) := by
  obtain ⟨A, j, hj, x, hx⟩ := Scheme.exists_Spec_apply_eq z
  let _ : IsOpenImmersion j := hj
  let r := Spec.preimage (j ≫ p)
  have h : SmoothOfRelativeDimension 1 (Spec.map r) := by
    change SmoothOfRelativeDimension 1 (Spec.map (Spec.preimage (j ≫ p)))
    rw [Spec.map_preimage]
    exact HasRingHomProperty.comp_of_isOpenImmersion (P := @SmoothOfRelativeDimension 1)
      j p inferInstance
  obtain ⟨s, hs, hLoc⟩ := (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)).mp h
  have hPoint : ∃ d ∈ s, d ∉ x.asIdeal := by
    by_contra! hNo
    exact x.isPrime.ne_top (top_unique (hs ▸ Ideal.span_le.mpr hNo))
  obtain ⟨d, hd, hNot⟩ := hPoint
  let T := Localization.Away d
  let ℓ := Spec.map (CommRingCat.ofHom (algebraMap A T))
  let i := ℓ ≫ j
  let _ : IsOpenImmersion ℓ := IsOpenImmersion.of_isLocalization d
  have hx' : x ∈ Set.range ℓ := by
    change x ∈ Set.range (PrimeSpectrum.comap (algebraMap A T))
    rw [PrimeSpectrum.localization_away_comap_range T d]
    exact hNot
  obtain ⟨t, ht⟩ := hx'
  have hComp : i ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap A T).comp r.hom)) := by
    change (ℓ ≫ j) ≫ p = Spec.map (r ≫ CommRingCat.ofHom (algebraMap A T))
    rw [Category.assoc, Spec.map_comp, Spec.map_preimage]
  have hRing : (Spec.preimage (i ≫ p)).hom = (algebraMap A T).comp r.hom := by
    rw [hComp, Spec.preimage_map]
    rfl
  let _ : Algebra R T := (Spec.preimage (i ≫ p)).hom.toAlgebra
  let _ : Algebra.IsStandardSmoothOfRelativeDimension 1 R T := by
    apply (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := 1)).mp
    change (Spec.preimage (i ≫ p)).hom.IsStandardSmoothOfRelativeDimension 1
    rw [hRing]
    exact hLoc d hd
  obtain ⟨D, T₀, _, _, hD, hSmooth, ⟨e⟩⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.exists_subalgebra_fg K R T 1
  obtain ⟨w, rfl⟩ := hD
  exact ⟨{
    ring := CommRingCat.of T
    intoOriginal := i
    open_intoOriginal := inferInstance
    point := t
    point_eq := (congrArg j ht).trans hx
    stage := w
    coefficients := T₀
    standardSmooth := hSmooth
    scalarIso := e.symm }⟩

/-- Both alternatives in the original relative curve chart cover carry
actual affine coefficient models at their chosen points. -/
theorem actualStableMarkedCurvePoint_finiteCoefficientAffineChart
    [DecidableEq R] {g n : ℕ} (F : StableMarkedCurveFamily (Spec (CommRingCat.of R)) g n)
    (x : F.prestable.curve) :
    (∃ (Z : Scheme.{0}) (j : Z ⟶ F.prestable.curve) (z : Z),
      j z = x ∧ IsOpenImmersion j ∧
        Nonempty (ActualSmoothAffineCoefficientNeighbourhood K R
          (j ≫ F.prestable.projection) z)) ∨
    (∃ (Z : Scheme.{0}) (j : Z ⟶ F.prestable.curve) (z : Z),
      j z = x ∧ Etale j ∧
      ∃ c : ActualRelativeStandardNodeChart F.prestable.projection j,
        Nonempty (ActualFiniteCoefficientNodalAffineNeighbourhood K R c z)) := by
  rcases actualStableMarkedCurvePoint_finiteCoefficientNodalChart K R F x with hSmooth | hNodal
  · obtain ⟨Z, j, z, hz, hOpen, hDim⟩ := hSmooth
    let _ : SmoothOfRelativeDimension 1 (j ≫ F.prestable.projection) := hDim
    exact Or.inl ⟨Z, j, z, hz, hOpen,
      exists_actualSmoothAffineCoefficientNeighbourhood K R (j ≫ F.prestable.projection) z⟩
  · exact Or.inr hNodal

end WP.AlgebraicGeometry.MarkedCurves
