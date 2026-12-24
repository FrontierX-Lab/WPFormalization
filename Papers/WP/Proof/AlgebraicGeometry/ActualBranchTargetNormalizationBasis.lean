import Papers.WP.Proof.AlgebraicGeometry.ActualBranchNormalizationBasis

/-! Every open on the marked branch target admits a basis of normalizable charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing
open SepTree SepTree.AxisChart

variable {X Y : Scheme.{0}}

theorem NormalizationBasis.backward (j : X ⟶ Y) [IsOpenImmersion j] (x : X)
    (h : NormalizationBasis (j x)) : NormalizationBasis x := by
  intro U hx
  obtain ⟨W, hw, hl, ha, hd, hn⟩ := h (j ''ᵁ U) ⟨x, hx, rfl⟩
  have hr : W ≤ j.opensRange := fun _ hz => Set.image_subset_range _ _ (hl hz)
  have he : j ''ᵁ (j ⁻¹ᵁ W) = W := by
    rw [j.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hr]
  have hj : j ⁻¹ᵁ W ≤ U := by
    rw [← j.preimage_image_eq U]
    exact fun _ h' => hl h'
  have hi : IsDomain Γ(Y, j ''ᵁ (j ⁻¹ᵁ W)) := he.symm ▸ hd
  have hf : FiniteNormalization Γ(Y, j ''ᵁ (j ⁻¹ᵁ W)) := he.symm ▸ hn
  let e := (j.appIso (j ⁻¹ᵁ W)).commRingCatIsoToRingEquiv
  exact ⟨_, hw, hj, ha.preimage_of_isOpenImmersion j hr,
    Function.Injective.isDomain e.symm e.symm.injective, hf.equiv e⟩

variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℂ R]

set_option maxHeartbeats 1300000 in
-- The first two conic charts are affine lines and the third is the quadratic chart.
theorem conic_normalization_basis (hr : FiniteNormalization (Polynomial R))
    {d : R} (hd : d ≠ 0) (x : conic d) : NormalizationBasis x := by
  let ρ := parameter d
  obtain ⟨i, z, rfl⟩ := (BaseChange.chartCover ℂ R ρ).exists_eq x
  apply NormalizationBasis.forward _ z
  change Fin 3 at i
  fin_cases i
  · exact normalization_spec hr z
  · exact normalization_spec hr z
  · let A := BaseChange.AffineQuotient ℂ R ρ
    have h : BaseChange.scalarValue ℂ R ρ ≠ 0 := by
      change Polynomial.eval₂ (algebraMap ℂ R) d Polynomial.X ≠ 0
      rwa [Polynomial.eval₂_X]
    have : IsDomain A := node_domain _ h
    exact normalization_spec (node_normalization _ h hr) z

variable [ValuationRing R]

theorem target_normalization_basis (K : Type) [Field K] [Algebra R K] [IsFractionRing R K]
    [IsAlgClosed K] {p : X ⟶ Spec (CommRingCat.of R)} (h : Charts p) (x : X) :
    NormalizationBasis x := by
  obtain ⟨T, j, z, d, v, rfl, hd, _, _, _⟩ := h x
  apply NormalizationBasis.forward j z
  exact NormalizationBasis.backward v z (conic_normalization_basis (line_normalization R K) hd _)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
