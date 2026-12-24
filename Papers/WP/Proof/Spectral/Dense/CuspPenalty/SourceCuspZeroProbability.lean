import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PhysicalCuspZeroScale
import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspEigenvalue
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

/-! The same actual cusp atlas and SL lift are used for the form in
Proposition R.1 and the cuspidal eigenspaces of Corollary 18.4. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Classical ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.DenseGeometry

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.DenseCuspZero WP.V5.DenseShifts WP.V5.DenseCapCount WP.V5.DenseScales
universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {B : SourceBundle A hcA} (W : ClassicalWPSource B)
  (T : MulticurveTopology.{u,v,w,z} G H)

/-- The Appendix R form bottom on the exact quotient used by the source
operator. The finite unstable prefix has no effect on the dense probabilities. -/
def sourceCuspZeroEta (b : ℝ) (g n : ℕ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  if hs : Stable g n then
    eta (Γ := (sourceLift W g n hs X).group) ((W.typeData g n hs).sourceCusps X).atlas b
  else 0

theorem source_cusp_zero_eta_eq (b : ℝ) {g n : ℕ} (hs : Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    sourceCuspZeroEta W b g n X =
      eta (Γ := (sourceLift W g n hs X).group) ((W.typeData g n hs).sourceCusps X).atlas b := by
  simp only [sourceCuspZeroEta, dite_eq_left hs]

/-- Proposition R.1 for the real source cusp-zero form, with the remaining
deterministic (R.2) comparison explicitly stated on that same surface. -/
theorem source_cusp_zero_proposition_r1_of_r2
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    (hR2 : ∀ g n : ℕ, 2 ≤ g → ∀ (hs : Stable g n) (X : G.Moduli g n (fun _ => 0)),
      ENNReal.ofReal (c * min 1 ((markedGeodesicPenaltyInfimum T (b/2) X)^2)) ≤
        eta (Γ := (sourceLift W g n hs X).group) ((W.typeData g n hs).sourceCusps X).atlas b) :
    (∃ C t₀ K : ℝ, 0 < C ∧ 0 < t₀ ∧ 0 < K ∧
      ∀ g n : ℕ, K ≤ (g:ℝ) → K*(g:ℝ) ≤ n → ∀ t : ℝ, 0 < t → t < t₀ →
        wpProbability G g n {X | sourceCuspZeroEta W b g n X ≤ ENNReal.ofReal t} ≤
          ENNReal.ofReal (C*((n:ℝ)^2/Real.sqrt (g:ℝ)*t^3+t/Real.sqrt (n:ℝ)))) ∧
    (∀ (n : ℕ → ℕ), DenseGrowth n → ∀ L : ℝ,
      Tendsto (fun g => wpProbability G g (n g)
        {X | ENNReal.ofReal (denseS P g (n g)) * sourceCuspZeroEta W b g (n g) X ≤ ENNReal.ofReal L})
        atTop (𝓝 0)) := by
  have h₂ : ∀ g n : ℕ, 2 ≤ g → ∀ X,
      ENNReal.ofReal (c * min 1 ((markedGeodesicPenaltyInfimum T (b/2) X)^2)) ≤
        sourceCuspZeroEta W b g n X := by
    intro g n hg X
    have hs : Stable g n := by unfold Stable; omega
    rw [source_cusp_zero_eta_eq W b hs]
    exact hR2 g n hg hs X
  exact ⟨actual_cusp_zero_lower_tail_of_r2 T RG MI _ (half_pos hb) hc h₂,
    actual_cusp_zero_scaled_probability_of_r2 T RG MI _ (half_pos hb) hc h₂⟩

variable (hG : SourceGraphCertificates W)

/-- A positive cuspidal vector of the original operator in the original
A-normalized window, with no assumptions on multiplicity. -/
def sourceMicroscopicCuspidalEvent (g n : ℕ) (L : ℝ) :
    Set (G.Moduli g n (fun _ => 0)) :=
  {X | ∃ (hs : Stable g n) (lam : ℝ), 0 < lam ∧ lam ≤ L/supercriticalScale P g n ∧
    ∃ u : ActualPDE.L2Space (sourceLift W g n hs X).group, u ≠ 0 ∧
      u ∈ Cusps.cuspidalEigenspace (Γ := (sourceLift W g n hs X).group) ((W.typeData g n hs).sourceCusps X).atlas
        (hG g n hs X) lam}

/-- The cusp-zero scale bound excludes every actual microscopic cusp
vector, independently of how that bound was proved. -/
theorem source_dense_microscopic_cuspidal_exclusion_of_scaled
    (b : ℝ) (hdeep : 1/(2*Real.sinh (1/4)) < b⁻¹)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (L : ℝ)
    (hScale : ∀ L' : ℝ,
      Tendsto (fun g => wpProbability G g (n g)
        {X | ENNReal.ofReal (denseS P g (n g)) * sourceCuspZeroEta W b g (n g) X ≤ ENNReal.ofReal L'})
        atTop (𝓝 0)) :
    Tendsto (fun g => wpProbability G g (n g) (sourceMicroscopicCuspidalEvent W hG g (n g) L))
      atTop (𝓝 0) := by
  have hp : 0 < physicalP := by unfold physicalP; positivity
  have hratio := actual_scale_quotient_tendsto P n ((dense_cusps_tendsto n hn).eventually_ge_atTop 2)
  have hS := (actual_cusp_zero_microscopic_scale P n hn).1
  have hlim := hScale (2*L/physicalP)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le)
  filter_upwards [hS.eventually_gt_atTop 0, hratio.eventually_const_lt (half_lt_self hp)]
    with g hSg hR
  apply measure_mono
  rintro X ⟨hs,lam,hlam,hLam,u,hu,heigen⟩
  have hR' : physicalP/2*denseS P g (n g) ≤ supercriticalScale P g (n g) :=
    (le_div_iff₀ hSg).mp hR.le
  have hA : 0 < supercriticalScale P g (n g) := (mul_pos (half_pos hp) hSg).trans_le hR'
  have hLamA := (le_div_iff₀ hA).mp hLam
  have hLamS := mul_le_mul_of_nonneg_right hR' hlam.le
  have hLamBound : denseS P g (n g)*lam ≤ 2*L/physicalP :=
    (le_div_iff₀ hp).mpr (by nlinarith only [hLamA,hLamS])
  have hη := eta_le_cuspidal_eigenvalue (Γ := (sourceLift W g (n g) hs X).group)
    ((W.typeData g (n g) hs).sourceCusps X).atlas b hdeep
    (hG g (n g) hs X) lam hlam.le u hu heigen
  change ENNReal.ofReal (denseS P g (n g)) * sourceCuspZeroEta W b g (n g) X ≤ _
  rw [source_cusp_zero_eta_eq W b hs]
  calc
    _ ≤ ENNReal.ofReal (denseS P g (n g)) * ENNReal.ofReal lam := by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hSg.le]
      exact ENNReal.ofReal_le_ofReal hLamBound


/-- Corollary 18.4's cuspidal exclusion on every dense sequence, conditional
only on the remaining deterministic comparison from Proposition R.1 and
the independently classical WP geometry and actual operator inputs. -/
theorem source_dense_microscopic_cuspidal_exclusion_of_r2
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hdeep : 1/(2*Real.sinh (1/4)) < b⁻¹)
    (hR2 : ∀ g n : ℕ, 2 ≤ g → ∀ (hs : Stable g n) (X : G.Moduli g n (fun _ => 0)),
      ENNReal.ofReal (c * min 1 ((markedGeodesicPenaltyInfimum T (b/2) X)^2)) ≤
        eta (Γ := (sourceLift W g n hs X).group) ((W.typeData g n hs).sourceCusps X).atlas b)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (L : ℝ) (_hL : 0 < L) :
    Tendsto (fun g => wpProbability G g (n g) (sourceMicroscopicCuspidalEvent W hG g (n g) L))
      atTop (𝓝 0) :=
  source_dense_microscopic_cuspidal_exclusion_of_scaled W hG b hdeep n hn L
    ((source_cusp_zero_proposition_r1_of_r2 W T RG MI hb hc hR2).2 n hn)


/-- The spectral split below the continuous threshold turns the actual
vector-exclusion event into equality of entire eigenspaces. -/
theorem source_eigenspace_eq_residual_of_no_cuspidal
    {g n : ℕ} {hs : Stable g n} {X : G.Moduli g n (fun _ => 0)} {L lam : ℝ}
    (hSplit : Cusps.SpectralSplitIdentificationTarget (Γ := (sourceLift W g n hs X).group)
      ((W.typeData g n hs).sourceCusps X).atlas (hG g n hs X))
    (hX : X ∉ sourceMicroscopicCuspidalEvent W hG g n L)
    (hlam : 0 < lam) (hquarter : lam < 1/4) (hwindow : lam ≤ L/supercriticalScale P g n) :
    PartialSpectral.eigenspace (ActualOperator.laplacian (sourceLift W g n hs X).group
      (hG g n hs X)) lam =
      Cusps.residualEigenspace (Γ := (sourceLift W g n hs X).group)
        ((W.typeData g n hs).sourceCusps X).atlas (hG g n hs X) lam := by
  have hbot : Cusps.cuspidalEigenspace (Γ := (sourceLift W g n hs X).group)
      ((W.typeData g n hs).sourceCusps X).atlas (hG g n hs X) lam = ⊥ := by
    refine le_antisymm (fun u hu => ?_) bot_le
    rw [Submodule.mem_bot]
    by_contra hne
    exact hX ⟨hs,lam,hlam,hwindow,u,hne,hu⟩
  rw [hSplit.2.2.1 lam ⟨hlam.le,hquarter⟩,hbot,bot_sup_eq]

/-- Full residuality in every fixed original microscopic window follows with
probability tending to one, including all multiplicities. -/
theorem source_dense_microscopic_full_residuality_of_r2
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (hSplit : ∀ g n hs X, Cusps.SpectralSplitIdentificationTarget (Γ := (sourceLift W g n hs X).group)
      ((W.typeData g n hs).sourceCusps X).atlas (hG g n hs X))
    {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hdeep : 1/(2*Real.sinh (1/4)) < b⁻¹)
    (hR2 : ∀ g n : ℕ, 2 ≤ g → ∀ (hs : Stable g n) (X : G.Moduli g n (fun _ => 0)),
      ENNReal.ofReal (c * min 1 ((markedGeodesicPenaltyInfimum T (b/2) X)^2)) ≤
        eta (Γ := (sourceLift W g n hs X).group) ((W.typeData g n hs).sourceCusps X).atlas b)
    (n : ℕ → ℕ) (hn : DenseGrowth n) (L : ℝ) (hL : 0 < L) :
    Tendsto (fun g => wpProbability G g (n g)
      {X | ∃ (hs : Stable g (n g)) (lam : ℝ),
        0 < lam ∧ lam < 1/4 ∧ lam ≤ L/supercriticalScale P g (n g) ∧
        PartialSpectral.eigenspace (ActualOperator.laplacian (sourceLift W g (n g) hs X).group
          (hG g (n g) hs X)) lam ≠
        Cusps.residualEigenspace (Γ := (sourceLift W g (n g) hs X).group)
          ((W.typeData g (n g) hs).sourceCusps X).atlas (hG g (n g) hs X) lam})
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (source_dense_microscopic_cuspidal_exclusion_of_r2 W T hG RG MI hb hc hdeep hR2 n hn L hL)
    (Eventually.of_forall fun _ => zero_le)
  refine Eventually.of_forall fun g => measure_mono ?_
  rintro X ⟨hs,lam,hlam,hquarter,hwindow,hne⟩
  by_contra hX
  exact hne (source_eigenspace_eq_residual_of_no_cuspidal W hG
    (hSplit g (n g) hs X) hX hlam hquarter hwindow)

end WP.V5.DenseGeometry
