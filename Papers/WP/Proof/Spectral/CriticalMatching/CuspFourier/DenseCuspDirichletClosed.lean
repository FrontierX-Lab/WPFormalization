import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletDensity
import Mathlib.Topology.Semicontinuity.Basic

/-! Limits for the actual zero-extension Dirichlet form. The dual energy
of the same ambient graph supplies the lower-semicontinuity argument. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.DenseCuspZero

open Filter MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Spectral.RelativeGeodesic WP.V5.DenseSpectral.ActualDualEnergy

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "area" => ActualPDE.surfaceArea Γ

/-- Every sublevel of the original ambient dual energy is closed in
actual L², since the tested affine functions are continuous. -/
theorem original_dual_energy_lowerSemicontinuous
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    LowerSemicontinuous (energy Γ hG) := by
  unfold energy
  apply lowerSemicontinuous_iSup
  intro v
  have h : Continuous (fun u : ActualOperator.H Γ =>
      (inner ℂ u (ActualOperator.laplacian Γ hG v)).re) :=
    Complex.continuous_re.comp (continuous_id.inner continuous_const)
  exact (ENNReal.continuous_ofReal.comp ((h.const_mul 2).sub continuous_const)).lowerSemicontinuous

/-- An actual ambient L² limit of form-Cauchy vectors is also their
limit in energy differences, with the original spectral form exactly. -/
theorem original_dual_energy_tendsto_of_form_cauchy
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (v : ℕ → ActualOperator.H Γ) (u : ActualOperator.H Γ)
    (h : Tendsto v atTop (𝓝 u))
    (hc : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m → energy Γ hG (v n - v m) ≤ ε) :
    Tendsto (fun n => energy Γ hG (u - v n)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ,hδ₀,hδε⟩ := exists_between hε
  obtain ⟨N,hN⟩ := hc δ hδ₀
  filter_upwards [eventually_ge_atTop N] with m hm
  have hClosed := (original_dual_energy_lowerSemicontinuous hG).isClosed_preimage δ
  have hDiff : Tendsto (fun n => v n - v m) atTop (𝓝 (u - v m)) := h.sub tendsto_const_nhds
  have hMem : ∀ᶠ n in atTop, v n - v m ∈ (energy Γ hG) ⁻¹' Iic δ :=
    (eventually_ge_atTop N).mono fun n hn => hN n m hn hm
  exact (show energy Γ hG (u - v m) ≤ δ from hClosed.mem_of_tendsto hDiff hMem).trans hδε.le

/-- A form-Cauchy sequence from the original compact-interior smooth core
has its actual L² limit in the zero-extension form domain. -/
theorem hasCoreDirichletForm_of_smooth_form_cauchy (M : Set (ActualPDE.Surface Γ))
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 area)
    (F : ℕ → ActualPDE.Surface Γ → ℂ) (hF : ∀ n, ActualPDE.IsSmoothSquareIntegrable Γ (F n))
    (hCompact : ∀ n, HasCompactSupport (F n) ∧ tsupport (F n) ⊆ interior M)
    (hMass : Tendsto (fun n => (hF n).2.toLp (F n)) atTop (𝓝 (hf.toLp f)))
    (hFE : ∀ n, weakEnergy Γ (F n) < ⊤)
    (hC : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      weakEnergy Γ (F n - F m) ≤ ε) : HasCoreDirichletForm M f := by
  let v (n : ℕ) := (hF n).2.toLp (F n)
  let u := hf.toLp f
  change Tendsto v atTop (𝓝 u) at hMass
  obtain ⟨N, hN⟩ := hC 1 (by norm_num)
  let B := 2 * weakEnergy Γ (F N) + 2
  have hB : B < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) (hFE N), by norm_num⟩
  have hD (g k : ActualPDE.Surface Γ → ℂ) (hg : MemLp g 2 area) (hk : MemLp k 2 area) :
      weakEnergy Γ (g - k) = energy Γ hG (hg.toLp g - hk.toLp k) := by
    rw [← ApprovedClassical.actual_form_dictionary Γ hG (g - k) (hg.sub hk), MemLp.toLp_sub]
  have hClosed := (original_dual_energy_lowerSemicontinuous hG).isClosed_preimage B
  have hMem : ∀ᶠ n in atTop, v n ∈ (energy Γ hG) ⁻¹' Iic B := by
    filter_upwards [eventually_ge_atTop N] with n hn
    change energy Γ hG (v n) ≤ B
    rw [ApprovedClassical.actual_form_dictionary Γ hG (F n) (hF n).2]
    have hErr := hN N n le_rfl hn
    have hYoung := weakEnergy_sub_young (F N) (F N-F n) (hFE N)
      (hErr.trans_lt (by norm_num)) 1 (by norm_num)
    rw [sub_sub_cancel] at hYoung
    norm_num at hYoung
    refine hYoung.trans ?_
    dsimp only [B]
    simpa only [mul_one] using
      add_le_add (le_refl (2 * weakEnergy Γ (F N)))
        (mul_le_mul_of_nonneg_left hErr (by norm_num : (0 : ℝ≥0∞) ≤ 2))
  have hE : weakEnergy Γ f < ⊤ := by
    rw [← ApprovedClassical.actual_form_dictionary Γ hG f hf]
    exact (show energy Γ hG u ≤ B from hClosed.mem_of_tendsto hMass hMem).trans_lt hB
  have hC' : ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ n m, N ≤ n → N ≤ m →
      energy Γ hG (v n - v m) ≤ ε := by
    intro ε hε
    obtain ⟨N,hN⟩ := hC ε hε
    refine ⟨N,fun n m hn hm => ?_⟩
    rw [← hD (F n) (F m) (hF n).2 (hF m).2]
    exact hN n m hn hm
  refine ⟨hf,hE,F,fun n => ⟨hF n,(hCompact n).1,(hCompact n).2,hFE n⟩,?_,?_⟩
  · have hDiff : Tendsto (fun n => u - v n) atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := u)).sub hMass
    have hEq (n : ℕ) : squareMass (f-F n) univ = ENNReal.ofReal (‖u-v n‖^2) := by
      rw [squareMass, Measure.restrict_univ,
        l2_square_mass_eq area (hf.sub (hF n).2), MemLp.toLp_sub]
    simpa only [hEq, norm_zero, zero_pow (show (2:ℕ) ≠ 0 by norm_num), ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (hDiff.norm.pow 2)
  · simpa only [hD f (F _) hf (hF _).2] using original_dual_energy_tendsto_of_form_cauchy hG v u hMass hC'

end WP.V5.Stage1.DenseCuspZero
