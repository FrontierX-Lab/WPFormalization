import Papers.WP.Proof.Local.CarrierCounting.Roots
import Papers.WP.Proof.Local.GenuineCutModuli.Objects

noncomputable section
set_option autoImplicit false
universe u v
namespace WP.V5.Stage1.CarrierCount
open Set MeasureTheory WP.External WP.V5.GenuineChildCut
open scoped ENNReal BigOperators

/-- The ORIGINAL full product WP measure has exactly the product of the SAME
physical child volumes. Finiteness follows from normal stable/nonnegative
WP geometry, not from a paper estimate or probability normalization. -/
theorem actual_child_wp_total_mass {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {n r : ℕ} (D : MulticurveCutData n r)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))
    (x : Fin r → ℝ) (hx : ∀e, 0 ≤ x e) :
    pieceWP (G := G) D x univ =
      ∏ c, ENNReal.ofReal (wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)) := by
  have hL (c : Fin D.components) (i : Fin (D.boundaryCount c)) : 0 ≤ D.boundaryLengths x c i := by
    unfold MulticurveCutData.boundaryLengths
    split
    · exact le_rfl
    · exact hx _
  have hfinite (c : Fin D.components) := G.finite_volume _ _ _ (st c) (hL c)
  let (c : Fin D.components) : IsFiniteMeasure
      (G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)) := ⟨lt_top_iff_ne_top.mpr (hfinite c)⟩
  rw [pieceWP,Measure.pi_univ]
  apply Finset.prod_congr rfl
  intro c _hc
  exact (ENNReal.ofReal_toReal (hfinite c)).symm

/-- Counting ALL legal distinguished children gives a fixed full-Aut invariant
observable, and its true inner integral is the actual product WP mass. -/
theorem actual_child_root_count_integral {P : WP.PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {n r : ℕ} (D : MulticurveCutData n r)
    (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c)) (M : ℕ)
    (x : Fin r → ℝ) (hx : ∀e, 0 ≤ x e) :
    (∫⁻_Y : PieceTuple (G := G) D x, ((eligibleRoots D M).card : ℝ≥0∞) ∂pieceWP (G := G) D x) =
      ((eligibleRoots D M).card : ℝ≥0∞) *
        ∏ c, ENNReal.ofReal (wpVolume G (D.genus c) (D.boundaryCount c) (D.boundaryLengths x c)) := by
  rw [lintegral_const,actual_child_wp_total_mass G D st x hx]

end WP.V5.Stage1.CarrierCount
