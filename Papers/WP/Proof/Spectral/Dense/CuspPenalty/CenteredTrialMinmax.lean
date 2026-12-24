import Papers.WP.Proof.Spectral.Dense.CuspPenalty.CenteredTrialNorm

/-! The original P.2 centered finite trial subspace uses all k disjoint
directions, with no loss of one cap. It is inserted into the existing
same-operator complete-form min–max theorem. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory Finset
open scoped ENNReal UpperHalfPlane MatrixGroups InnerProductSpace

namespace WP.V5.DenseGeometry
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.DenseSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]

/-- The lower bound from the full centered k-dimensional trial space.
The only form estimate supplied here is for the true weakly assembled
centered combinations; the verified norm and min–max are internal. -/
theorem actual_centered_disjoint_trial_count {k : ℕ}
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (hnc : ¬ IsCompact (univ : Set (ActualPDE.Surface Γ))) (hOne : oneL2 Γ ≠ 0)
    (v : Fin k → ActualPDE.L2Space Γ) (B A E : Fin k → ℝ) (η t : ℝ)
    (hB : ∀ i, 0 < B i) (hη : 0 < η) (ht : 0 < t) (ht4 : t < 1/4)
    (hOrt : ∀ i j, i ≠ j → inner ℂ (v i) (v j) = 0)
    (hMass : ∀ i, B i-A i ≤ ‖v i‖^2)
    (hMean : ∀ i, ‖inner ℂ (oneL2 Γ) (v i)‖ ≤ B i)
    (hGood : ∀ i, η*B i ≤ B i-A i-((∑ j, B j)/‖oneL2 Γ‖^2)*B i)
    (hE : ∀ i, E i ≤ t*(η*B i))
    (hComb : ∀ a : Fin k → ℂ,
      ActualDualEnergy.energy Γ hG (centerCapTrial (oneL2 Γ) (∑ i, a i • v i)) ≤
        ENNReal.ofReal (∑ i, ‖a i‖^2*E i)) :
    (k:ℝ≥0∞) ≤ pointSpectralMeasure (laplacian Γ hG) (Ioc 0 t) := by
  let J := (centerCapTrial (oneL2 Γ)).comp (Fintype.linearCombination ℂ v)
  have hJ (a : Fin k → ℂ) : J a=centerCapTrial (oneL2 Γ) (∑ i, a i • v i) :=
    congrArg (centerCapTrial (oneL2 Γ)) (Fintype.linearCombination_apply ℂ v a)
  have hN (a : Fin k → ℂ) : ∑ i, ‖a i‖^2*(η*B i) ≤ ‖J a‖^2 := by
    have h := centered_disjoint_trial_norm (oneL2 Γ) hOne v B A (fun i => (hB i).le) hOrt hMass hMean a
    rw [hJ]
    apply le_trans _ h
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    exact (mul_le_mul_of_nonneg_left (hGood i) (sq_nonneg _)).trans_eq (by ring)
  have hInj : Function.Injective J := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    have h := hN a
    rw [ha,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] at h
    funext i
    have hsingle := Finset.single_le_sum (f:=fun j => ‖a j‖^2*(η*B j))
      (fun j _ => mul_nonneg (sq_nonneg _) (mul_pos hη (hB j)).le) (Finset.mem_univ i)
    have hz := nonpos_of_mul_nonpos_left (hsingle.trans h) (mul_pos hη (hB i))
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (a i)])
  let V := LinearMap.range J
  let : FiniteDimensional ℂ V := LinearMap.finiteDimensional_range J
  have hV : V ≤ (laplacian Γ hG).kerᗮ := by
    have hker : eigenspace (laplacian Γ hG) 0 = (laplacian Γ hG).ker := by simp [eigenspace,LinearPMap.ker]
    rw [←hker,zero_eigenspace_eq_constants Γ hG]
    rintro f ⟨a,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (by
      rw [hJ]
      exact centerCapTrial_inner_zero hOne _)
  have hE' (f : ActualPDE.L2Space Γ) (hf : f ∈ V) :
      ActualDualEnergy.energy Γ hG f ≤ ENNReal.ofReal (t*‖f‖^2) := by
    obtain ⟨a,rfl⟩ := hf
    refine (by simpa only [hJ] using hComb a : ActualDualEnergy.energy Γ hG (J a) ≤ _).trans ?_
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ i, ‖a i‖^2*(t*(η*B i)) := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hE i) (sq_nonneg _)
      _ = t*∑ i, ‖a i‖^2*(η*B i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hN a) ht.le
  have hgap : essentialRealSpectrum (laplacian Γ hG) ∩ Iio (1/4 : ℝ) = ∅ := by
    rw [(finite_area_noncompact_spectrum Γ hG hnc).2.1,Ici_inter_Iio,Set.Ico_self]
  have he := WP.V5.Stage1.FermiCollar.ApprovedClassical.actual_complete_form_minmax Γ hG
    (laplacian_selfAdjoint Γ hG) (laplacian_nonnegative Γ hG)
    (1/4) (by norm_num) hgap V inferInstance hV t ht ht4 hE'
  have hdim : Module.finrank ℂ V = k := by
    rw [LinearMap.finrank_range_of_inj hInj,Module.finrank_fintype_fun_eq_card,Fintype.card_fin]
  rwa [hdim] at he

end WP.V5.DenseGeometry
