import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspNativePenaltyCountCover
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalPenaltyProbability
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalCuspZeroScale
import Papers.WP.Proof.Local.ActualSourceCuspLabels

/-! The Appendix R.4 bound and Proposition R.1 on the same original
cusp-zero spectral source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.Stage1.DenseCuspZero

open WP WP.External WP.External.HyperbolicPacking WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving.Wrappers WP.V5.DenseGeometry WP.V5.DenseScales WP.V5.DenseShifts

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- Penalized geodesic infimum in the very lift used by the original
cusp-zero form. The unstable prefix uses the same harmless convention
as the existing source spectral quantities. -/
def sourceNativeGeodesicPenalty (β : ℝ) (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  if hst : Stable g n then nativeGeodesicPenaltyInfimum (sourceLift W g n hst X).group β else 0

lemma source_native_geodesic_penalty_eq (β : ℝ) {g n : ℕ} (hst : Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    sourceNativeGeodesicPenalty W β g n X =
      nativeGeodesicPenaltyInfimum (sourceLift W g n hst X).group β := by
  simp only [sourceNativeGeodesicPenalty, dite_eq_left hst]

variable (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
  (Slices : ClassicalBorderedSlices W)

include RG MI Slices in
/-- The original R.4 WP tail for the actual native geodesic infimum.
The sum uses the original cusp labels and all actual proper shapes. -/
theorem source_native_geodesic_penalty_probability :
    ∃ C K u₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n →
        ∀ β u : ℝ, 0 < u → u ≤ u₀ → 12*Real.pi*u ≤ β →
          wpProbability G g n {X | sourceNativeGeodesicPenalty W β g n X ≤ u} ≤
            ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*u^6+u^2/Real.sqrt (n:ℝ))) := by
  obtain ⟨C,K,u₀,hC,hK,hu₀,g₀,hInt⟩ := original_penalty_six_integrals_bound T RG MI
  refine ⟨64*C,K,u₀/2,by positivity,hK,by positivity,max 3 g₀,?_⟩
  intro g n hg hn β u hu hu' hβ
  have hg₃ : 3 ≤ g := (le_max_left _ _).trans hg
  have hg₀ : g₀ ≤ g := (le_max_right _ _).trans hg
  have hgn : g ≤ n := by
    exact_mod_cast ((by simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right hK (Nat.cast_nonneg g)).trans hn) : (g:ℝ) ≤ n)
  have hst : Stable g n := by unfold Stable; omega
  obtain ⟨labels,hLabels⟩ := WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hc W g n hst
  have hCover := source_native_penalty_measure_le_counts A hc T labels W RG MI Slices
    hg₃ hgn hst hLabels β u hu hβ
  have hβ' : 4*Real.pi*(2*u) ≤ β := by nlinarith only [hβ, mul_nonneg Real.pi_pos.le hu.le]
  have hBound := hInt g n hg₀ hn β (2*u) (by positivity) (by linarith) hβ'
  simp_rw [source_native_geodesic_penalty_eq W β hst]
  apply (hCover.trans hBound).trans
  apply ENNReal.ofReal_le_ofReal
  have hB : 0 ≤ u^2/Real.sqrt (n:ℝ) := by positivity
  calc
    _ = C*(64*((n:ℝ)^2/Real.sqrt (g:ℝ)*u^6)+4*(u^2/Real.sqrt (n:ℝ))) := by ring
    _ ≤ _ := by nlinarith only [mul_nonneg hC.le hB]

include RG MI Slices in
/-- Proposition R.1 on the exact original cusp-zero form, using the
registered all-Dirichlet Cheeger estimate on its compact core. -/
theorem source_native_cusp_zero_proposition_r1
    (hCheeger : CompactCoreDirichletCheegerInput)
    {b : ℝ} (hb : 0 < b) (hSmall : b * Real.exp 1 < 2 * Real.sinh (1 / 4)) :
    (∃ C t₀ K : ℝ, 0 < C ∧ 0 < t₀ ∧ 0 < K ∧
      ∀ g n : ℕ, K ≤ (g:ℝ) → K*(g:ℝ) ≤ n → ∀ t : ℝ, 0 < t → t < t₀ →
        wpProbability G g n {X | sourceCuspZeroEta W b g n X ≤ ENNReal.ofReal t} ≤
          ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*t^3+t/Real.sqrt (n:ℝ)))) ∧
    (∀ (n : ℕ → ℕ), DenseGrowth n → ∀ L : ℝ,
      Tendsto (fun g => wpProbability G g (n g)
        {X | ENNReal.ofReal (denseS P g (n g)) * sourceCuspZeroEta W b g (n g) X ≤ ENNReal.ofReal L})
        atTop (𝓝 0)) := by
  obtain ⟨c,hc₁,hR2⟩ := source_cusp_zero_ge_native_penalty W hCheeger hb hSmall
  let β := b / 2
  have hβ : 0 < β := half_pos hb
  have hNN (g n : ℕ) (hg : 2 ≤ g) (X : G.Moduli g n (fun _ => 0)) :
      0 ≤ sourceNativeGeodesicPenalty W β g n X := by
    have hst : Stable g n := by unfold Stable; omega
    rw [source_native_geodesic_penalty_eq W β hst]
    exact native_geodesic_penalty_infimum_nonneg _ β hβ.le
  have hCompare (g n : ℕ) (hg : 2 ≤ g) (X : G.Moduli g n (fun _ => 0)) :
      ENNReal.ofReal (c * min 1 (sourceNativeGeodesicPenalty W β g n X ^ 2)) ≤ sourceCuspZeroEta W b g n X := by
    have hst : Stable g n := by unfold Stable; omega
    rw [source_native_geodesic_penalty_eq W β hst]
    exact hR2 hst X
  obtain ⟨C,K,u₀,hC,hK,hu₀,g₀,hBound⟩ := source_native_geodesic_penalty_probability W T RG MI Slices
  have hTail := actual_cusp_zero_lower_tail_from_penalty (sourceCuspZeroEta W b)
    (sourceNativeGeodesicPenalty W β) hβ hc₁ hNN hCompare
    ⟨C,K,u₀,hC,hK,hu₀,g₀,fun g n hg hn u hu hU hβU => hBound g n hg hn β u hu hU hβU⟩
  exact ⟨hTail, actual_cusp_zero_scaled_probability_from_tail (sourceCuspZeroEta W b) hTail⟩

end WP.V5.Stage1.DenseCuspZero
