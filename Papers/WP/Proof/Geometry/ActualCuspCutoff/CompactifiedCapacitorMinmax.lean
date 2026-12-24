import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorVariational
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedActualCompleteFormMinmax

/-! Actual variational levels and the positive spectral count supplied by
a finite trial subspace of the original complete closed form. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical InnerProductSpace

namespace WP.V5.Spectral.PlanarCutoffs

open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Stage1.FermiCollar.ApprovedClassical
open WP.V5.DenseSpectral

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (hG : GraphSingleValued (closedDifferentialGraph Δ))

/-- Zero-indexed min–max of the actual finite-energy form on original
L². The form is infinity outside its domain, so such test subspaces
cannot improve a finite upper bound. -/
def originalClosedVariationalLevel (j : ℕ) : ℝ≥0∞ :=
  ⨅ (V : Submodule ℂ (ActualPDE.L2Space Δ)) (_ : FiniteDimensional ℂ V)
    (_ : Module.finrank ℂ V = j+1),
    ⨆ (f : V) (_ : (f : ActualPDE.L2Space Δ) ≠ 0),
      ActualDualEnergy.energy Δ hG f / ENNReal.ofReal (‖(f : ActualPDE.L2Space Δ)‖^2)

theorem originalClosedVariationalLevel_le_of_subspace (j : ℕ) (t : ℝ) (ht : 0 ≤ t)
    (V : Submodule ℂ (ActualPDE.L2Space Δ)) (hV : FiniteDimensional ℂ V)
    (hDim : Module.finrank ℂ V = j+1)
    (hRayleigh : ∀ f ∈ V, ActualDualEnergy.energy Δ hG f ≤ ENNReal.ofReal (t * ‖f‖^2)) :
    originalClosedVariationalLevel Δ hG j ≤ ENNReal.ofReal t := by
  unfold originalClosedVariationalLevel
  refine iInf_le_of_le V (iInf_le_of_le hV (iInf_le_of_le hDim ?_))
  apply iSup_le
  intro f
  apply iSup_le
  intro hf
  have hpos : 0 < ‖(f : ActualPDE.L2Space Δ)‖^2 := pow_pos (norm_pos_iff.mpr hf) 2
  have hnonzero : ENNReal.ofReal (‖(f : ActualPDE.L2Space Δ)‖^2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  apply (ENNReal.div_le_iff_le_mul (Or.inl hnonzero) (Or.inl ENNReal.ofReal_ne_top)).mpr
  rw [←ENNReal.ofReal_mul ht]
  exact hRayleigh f f.property

/-- Below the actual essential threshold a subspace of dimension j+1
supplies at least j positive eigenvalues on the same original surface. -/
theorem original_positive_count_of_variational_subspace
    [IsFiniteMeasure (ActualPDE.surfaceArea Δ)]
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Δ)))
    (j : ℕ) (t : ℝ) (ht : 0 < t) (ht4 : t < 1/4)
    (V : Submodule ℂ (ActualPDE.L2Space Δ)) (hV : FiniteDimensional ℂ V)
    (hDim : Module.finrank ℂ V = j+1)
    (hRayleigh : ∀ f ∈ V, ActualDualEnergy.energy Δ hG f ≤ ENNReal.ofReal (t * ‖f‖^2)) :
    (j : ℝ≥0∞) ≤ pointSpectralMeasure (laplacian Δ hG) (Ioc 0 t) := by
  let : FiniteDimensional ℂ V := hV
  let ψ := (innerₛₗ ℂ (oneL2 Δ)).comp V.subtype
  let J : LinearMap.ker ψ →ₗ[ℂ] ActualPDE.L2Space Δ := V.subtype.comp (LinearMap.ker ψ).subtype
  let U := LinearMap.range J
  have hInj : Function.Injective J := Subtype.val_injective.comp Subtype.val_injective
  have hUV : U ≤ V := by
    rintro f ⟨x,rfl⟩
    exact x.val.property
  let : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le hUV
  have hKer : eigenspace (laplacian Δ hG) 0 = (laplacian Δ hG).ker := by
    simp [eigenspace,LinearPMap.ker]
  have hU : U ≤ (laplacian Δ hG).kerᗮ := by
    rw [←hKer,zero_eigenspace_eq_constants Δ hG]
    rintro f ⟨x,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr x.property
  have hDimU : j ≤ Module.finrank ℂ U := by
    rw [LinearMap.finrank_range_of_inj hInj]
    have h := LinearMap.finrank_range_add_finrank_ker ψ
    have hb := Submodule.finrank_mono (le_top : LinearMap.range ψ ≤ ⊤)
    simp only [finrank_top, Module.finrank_self] at hb
    omega
  have hGap : essentialRealSpectrum (laplacian Δ hG) ∩ Iio (1/4 : ℝ) = ∅ := by
    rw [(finite_area_noncompact_spectrum Δ hG hnc).2.1,Ici_inter_Iio,Ico_self]
  have hBound := actual_complete_form_minmax Δ hG (laplacian_selfAdjoint Δ hG)
    (laplacian_nonnegative Δ hG) (1/4) (by norm_num) hGap U inferInstance hU t ht ht4
    (fun f hf => hRayleigh f (hUV hf))
  exact (show (j : ℝ≥0∞) ≤ Module.finrank ℂ U by exact_mod_cast hDimU).trans hBound

end WP.V5.Spectral.PlanarCutoffs
