import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.BoundaryMajorant
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutVolumeBound
import Papers.WP.Proof.Critical.CutGraphData

/-! Actual original one-curve inverse-length expectation, with fixed physical normalization. -/

noncomputable section
set_option autoImplicit false
universe u v
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Spectral.InverseShort
open WP WP.External WP.RandomGeometry

/-- Both physical copies of every seam are retained. -/
theorem actual_cut_volume_interval {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P)
    {n r : ℕ} (D : MulticurveCutData n r)
    (hs : ∀ c, Stable (D.genus c) (D.boundaryCount c))
    (hb : ∀ c, 1 ≤ D.boundaryCount c) (x : Fin r → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∏ c, cuspVolume G (D.genus c) (D.boundaryCount c)) ≤ D.volumeProduct G x ∧
    D.volumeProduct G x ≤ Real.exp (∑ i, x i) *
      (∏ c, cuspVolume G (D.genus c) (D.boundaryCount c)) := by
  have hp c := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G
    (D.genus c) (D.boundaryCount c) (hs c) (hb c)
  have h c := WP.V5.CoefficientsVolume.Continuation.geometric_boundary_majorant_nonempty
    P G (D.genus c) (D.boundaryCount c) (hs c) (hb c) (D.boundaryLengths x c)
    (multicurve_boundaryLengths_nonneg D x hx c)
  constructor
  · exact Finset.prod_le_prod₀ (fun c _ => (hp c).le)
      (fun c _ => by simpa only [one_mul] using (le_div_iff₀ (hp c)).mp (h c).1)
  · calc
      _ ≤ ∏ c, Real.exp ((∑ j, D.boundaryLengths x c j)/2) *
          cuspVolume G (D.genus c) (D.boundaryCount c) :=
        Finset.prod_le_prod₀ (fun c _ => by unfold wpVolume; positivity)
          (fun c _ => (div_le_iff₀ (hp c)).mp (h c).2.2)
      _ = _ := by rw [Finset.prod_mul_distrib, multicurve_boundary_exp_product]

end WP.V5.Spectral.InverseShort
