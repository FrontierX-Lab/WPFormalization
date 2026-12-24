import Papers.WP.Proof.Spectral.OperatorFormCore.HighEnergyPartialInverse
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ClassicalTargets.ActualCompleteFormMinmaxTarget
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteEigenspaceDimension
import Papers.WP.Proof.Spectral.CriticalMatching.PartialEigenspaceOrthogonality
import Papers.WP.Proof.Spectral.OperatorFormCore.DiscreteSpectrumBelowEssential
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped BigOperators ENNReal MatrixGroups UpperHalfPlane

namespace WP.V5.Stage1.FermiCollar.ApprovedClassical

open ClassicalTargets WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Stage1.CriticalMatching
open WP.V5.Spectral.OperatorFormCore

private theorem rank_positive_eigenspace_sum_le_point_measure
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A)
    (t : ℝ) (S : Finset ℝ) (hS : ∀ x ∈ S, x ∈ Ioc 0 t)
    [∀ x : S, FiniteDimensional ℂ (eigenspace A x.val)] :
    (Module.finrank ℂ (⨆ x : S, eigenspace A x.val : Submodule ℂ H) : ℝ≥0∞) ≤
      pointSpectralMeasure A (Ioc 0 t) := by
  classical
  have hFormal : A.IsFormalAdjoint A := by
    have h := A.adjoint_isFormalAdjoint hA.dense_domain
    rw [LinearPMap.isSelfAdjoint_def.mp hA] at h
    exact h
  have hOrth : Pairwise fun x y : S => Submodule.IsOrtho (eigenspace A x.val) (eigenspace A y.val) :=
    fun x y h => partial_eigenspaces_orthogonal A hFormal x.val y.val (Subtype.val_injective.ne h)
  rw [← Finset.sup_univ_eq_iSup, finrank_finset_sup_of_pairwise_orthogonal _ _ hOrth]
  simp only [Nat.cast_sum]
  unfold pointSpectralMeasure
  rw [Measure.sum_apply _ measurableSet_Ioc]
  calc
    (∑ x : S, (Module.finrank ℂ (eigenspace A x.val) : ℝ≥0∞)) =
        ∑ x ∈ S, (multiplicity A x • Measure.dirac x) (Ioc 0 t) := by
      rw [← Finset.sum_coe_sort S (fun x : ℝ => (multiplicity A x • Measure.dirac x) (Ioc 0 t))]
      apply Finset.sum_congr rfl
      intro x _
      rw [Measure.smul_apply, Measure.dirac_apply_of_mem (hS x.val x.property), smul_eq_mul, mul_one]
      exact (extendedDimension_eq_finrank _).symm
    _ ≤ ∑' x : ℝ, (multiplicity A x • Measure.dirac x) (Ioc 0 t) :=
      ENNReal.sum_le_tsum S

private theorem actual_dual_energy_exceeds_trial_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (t c : ℝ) (ht : 0 < t) (hc : c < t⁻¹)
    (u : ActualPDE.L2Space Γ) (hu : u ≠ 0)
    (v : (laplacian Γ hG).domain) (hav : laplacian Γ hG v = u) (hv : ‖(v : ActualPDE.L2Space Γ)‖ ≤ c * ‖u‖) :
    ENNReal.ofReal (t * ‖u‖ ^ 2) < WP.V5.DenseSpectral.ActualDualEnergy.energy Γ hG u := by
  let A := laplacian Γ hG
  let z : A.domain := (t : ℂ) • v
  have hz : A z = (t : ℂ) • u := by
    change A.toFun ((t : ℂ) • v) = _
    rw [map_smul]
    exact congrArg ((t : ℂ) • ·) hav
  have hPair : (inner ℂ (v : ActualPDE.L2Space Γ) u).re ≤ c * ‖u‖ ^ 2 := by
    calc
      (inner ℂ (v : ActualPDE.L2Space Γ) u).re ≤ ‖(v : ActualPDE.L2Space Γ)‖ * ‖u‖ :=
        re_inner_le_norm (𝕜 := ℂ) _ _
      _ ≤ (c * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
      _ = c * ‖u‖ ^ 2 := by ring
  have hct : t * c < 1 := by
    have h := mul_lt_mul_of_pos_left hc ht
    rwa [mul_inv_cancel₀ ht.ne'] at h
  refine lt_of_lt_of_le ?_ (le_iSup _ z)
  apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (mul_nonneg ht.le (sq_nonneg _))).2
  change t * ‖u‖ ^ 2 < 2 * (inner ℂ u (A z)).re - (inner ℂ (z : ActualPDE.L2Space Γ) (A z)).re
  rw [hz, show (z : ActualPDE.L2Space Γ) = (t : ℂ) • (v : ActualPDE.L2Space Γ) from rfl,
    inner_smul_left, inner_smul_right, inner_smul_right, Complex.conj_ofReal]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hSelf : (inner ℂ u u).re = ‖u‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) u
  rw [hSelf]
  have htNorm : 0 < t * ‖u‖ ^ 2 := mul_pos ht (sq_pos_of_pos (norm_pos_iff.mpr hu))
  have hh := mul_lt_mul_of_pos_right hct htNorm
  have hp := mul_le_mul_of_nonneg_left hPair (sq_nonneg t)
  nlinarith only [hh, hp]

theorem actual_complete_form_minmax_native
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)) :
    ActualCompleteFormMinmaxTarget Γ hG := by
  classical
  intro hA hPos τ _ hEss V hV hKer t ht htτ hTrial
  let A := laplacian Γ hG
  have hClosed : A.IsClosed := laplacian_isClosed Γ hG
  let S := realSpectrum A ∩ Ioc 0 t
  have hS : S.Finite :=
    (finite_nonnegative_realSpectrum_window_below_essential A hA hClosed hPos t τ htτ hEss).subset
      (fun _ hx => ⟨hx.1, hx.2.1.le, hx.2.2⟩)
  let s := hS.toFinset
  let E (x : s) := eigenspace A x.val
  let (x : s) : FiniteDimensional ℂ (E x) := by
    have hx := hS.mem_toFinset.mp x.property
    have hNot : x.val ∉ essentialRealSpectrum A := by
      intro he
      have h := (show x.val ∈ essentialRealSpectrum A ∩ Iio τ from ⟨he, hx.2.2.trans_lt htτ⟩)
      rwa [hEss] at h
    exact ((mem_realSpectrum_iff_isIsolatedFiniteMultiplicityEigenvalue A hNot).mp hx.1).2.1
  let W : Submodule ℂ (ActualPDE.L2Space Γ) := ⨆ x : s, E x
  let : FiniteDimensional ℂ W := by
    unfold W
    infer_instance
  let F : V →ₗ[ℂ] W := W.orthogonalProjectionOnto.toLinearMap.comp V.subtype
  obtain ⟨c, _, hC, hInv⟩ :=
    exists_actual_inverse_above_low_eigenspaces A hA hClosed hPos t τ ht htτ hEss
  have hInj : Function.Injective F := LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr <| by
    intro u hu
    have hUO : (u : ActualPDE.L2Space Γ) ∈ Wᗮ :=
      Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (LinearMap.mem_ker.mp hu)
    have hOrth (x : ℝ) (hx : x ∈ Ioc 0 t) : (u : ActualPDE.L2Space Γ) ∈ (eigenspace A x)ᗮ := by
      by_cases he : IsEigenvalue A x
      · let y : s := ⟨x, hS.mem_toFinset.mpr ⟨isEigenvalue_mem_realSpectrum A he, hx⟩⟩
        have hEW : eigenspace A x ≤ W := le_iSup E y
        exact Submodule.orthogonal_le hEW hUO
      · have hz : eigenspace A x = ⊥ := by simpa only [IsEigenvalue, not_not] using he
        rw [hz, Submodule.bot_orthogonal_eq_top]
        trivial
    by_contra hn
    have hUn : (u : ActualPDE.L2Space Γ) ≠ 0 :=
      fun hh => hn (by rw [show u = 0 from Subtype.ext hh]; exact (⊥ : Submodule ℂ V).zero_mem)
    obtain ⟨v, hav, hv⟩ := hInv u (hKer u.property) hOrth
    exact (not_lt_of_ge (hTrial u u.property))
      (actual_dual_energy_exceeds_trial_bound Γ hG t c ht hC u hUn v hav hv)
  have hDim := LinearMap.finrank_le_finrank_of_injective hInj
  exact (show (Module.finrank ℂ V : ℝ≥0∞) ≤ (Module.finrank ℂ W : ℝ≥0∞) by exact_mod_cast hDim).trans
    (rank_positive_eigenspace_sum_le_point_measure A hA t s (fun _ hx => (hS.mem_toFinset.mp hx).2))

end WP.V5.Stage1.FermiCollar.ApprovedClassical
