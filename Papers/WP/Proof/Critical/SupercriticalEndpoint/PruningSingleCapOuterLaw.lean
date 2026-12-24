import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningSingleCapConditional
import Papers.WP.Proof.Geometry.PositivePlanarFirstMoment.Weighted.PositiveIntegral

/-! The outer-length majorant is the exact original one-cut marginal. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory
open scoped Classical ENNReal UpperHalfPlane MatrixGroups
universe u v w z

namespace WP.V5.Stage1.PruningAttachment
open WP WP.External WP.RandomGeometry WP.Critical
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.Task2.CoefficientsWindows
open WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording

private theorem active_single_eq_extend (m : ℕ) (L : ℝ) :
    activeBoundaryLengths (show 1 ≤ m+1 by omega) (fun _ : Fin 1 => L) =
      extendBoundaryLengths (m+1) (fun _ : Fin 1 => L) := by
  funext i
  unfold activeBoundaryLengths extendBoundaryLengths
  rw [Fin.sum_univ_one]
  have he : Fin.castLE (show 1 ≤ m+1 by omega) (0 : Fin 1) = i ↔ i.val < 1 := by
    rw [Fin.ext_iff]
    change 0 = i.val ↔ i.val < 1
    omega
  by_cases h : i.val < 1
  · rw [ite_eq_left (he.mpr h), dite_eq_left h]
  · rw [ite_eq_right (mt he.mp h), dite_eq_right h]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) {g n : ℕ}

include T MI in
/-- The original planar cap one-point marginal at a prescribed cusp count.
Its density includes the actual outer twist Jacobian. -/
theorem outer_cap_length_marginal_eq (hg : 3 ≤ g) (k : ℕ) (hk : 2 ≤ k) (hkn : k ≤ n)
    (δ : ℝ) (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    (∫⁻ X : G.Moduli g n (fun _ => 0), typeSum H X k δ φ ∂wpProbability G g n) =
      ∫⁻ L in Ioc 0 δ, φ L * ENNReal.ofReal (outerCapVolumeDensity (G := G) g n k L * L) := by
  have hs : Stable g n := by unfold Stable; omega
  have hmass : G.wpMeasure g n (fun _ => 0) univ = ENNReal.ofReal (cuspVolume G g n) :=
    (ENNReal.ofReal_toReal (G.finite_volume g n _ hs (by simp))).symm
  have hv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs (by omega)
  have hCount : Fintype.card (GeneralPlanarStarOrbit T g n 1 (fun _ => k)) = n.choose k := by
    apply Nat.eq_of_mul_eq_mul_right k.factorial_pos
    have h := generalPlanarStarOrbit_card T g n 1 (fun _ => k) (by omega) (fun _ => hk)
    rw [Fin.prod_univ_one, Fin.sum_univ_one, Nat.descFactorial_eq_factorial_mul_choose, mul_comm k.factorial] at h
    exact h
  have hfinite : (G.wpMeasure g n (fun _ => 0) univ)⁻¹ *
      (n.choose k : ℝ≥0∞) ≠ ⊤ := by
    rw [hmass]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hv).ne') (by simp)
  rw [typeSum_lintegral H T MI (by omega) k hk hkn δ φ hφ, hCount,
    ← lintegral_const_mul' _ _ hfinite, restrict_Ioc_eq_restrict_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro L hL
  have hroot := oneBoundaryEnd_eq_wpVolume P G g (n-k) (by unfold Stable; omega) L hL.1
  have hleaf := oneBoundaryEnd_eq_wpVolume P G 0 k (by unfold Stable; omega) L hL.1
  rw [← active_single_eq_extend] at hroot hleaf
  dsimp only
  rw [hroot, hleaf, hmass]
  unfold outerCapVolumeDensity
  simp only [ENNReal.ofReal_mul' hL.1]
  rw [ENNReal.ofReal_div_of_pos hv]
  have hnum (R C : ℝ) :
      ENNReal.ofReal ((n.choose k : ℝ) * R * C) =
        (n.choose k : ℝ≥0∞) * ENNReal.ofReal (R * C) := by
    rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [hnum]
  simp only [div_eq_mul_inv]
  ac_rfl

variable (A : AmbientRealization H) (hc : CompleteAmbient A)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)

include Slices MI in
/-- The ambient conditional cap attachment inequality tested against every
finite nonnegative Borel function of the original outer curve length. -/
theorem native_nested_attachment_outer_cap_mean_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (hg : 3 ≤ g) (hn : 1 ≤ n)
      (_hLabels : SourceLabelsAgree A hc β W₀ (show Stable g n by unfold Stable; omega))
      (k : ℕ), 2 ≤ k → k ≤ n → ∀ (δ : ℝ), δ ≤ 1 →
      ∀ (φ : ℝ → ℝ≥0∞), Measurable φ → (∀ L, φ L ≠ ⊤) →
      Measurable (nativeNestedAttachmentTest T A hc β k δ φ) ∧
        (∫⁻ X, nativeNestedAttachmentTest T A hc β k δ φ X ∂wpProbability G g n) ≤
          ENNReal.ofReal (C*δ) * ∫⁻ X, typeSum H X k δ φ ∂wpProbability G g n := by
  obtain ⟨C,hC,h⟩ := native_nested_attachment_test_expectation_le T A hc β W₀ Slices MI
  refine ⟨C,hC,?_⟩
  intro hg hn hLabels k hk hkn δ hδ φ hφ hφfinite
  rw [outer_cap_length_marginal_eq T MI hg k hk hkn δ φ hφ]
  exact h hg hn hLabels k hk hkn δ hδ φ hφ hφfinite

end WP.V5.Stage1.PruningAttachment
