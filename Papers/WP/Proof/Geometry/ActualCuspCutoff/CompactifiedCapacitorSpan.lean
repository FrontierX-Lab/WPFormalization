import Papers.WP.Proof.Geometry.ActualCuspCutoff.CompactifiedCapacitorDomain
import Papers.WP.Proof.Geometry.ActualWeakGradient.SeparatedTrialEnergy
import Papers.WP.Proof.Spectral.FixedEnergy.DisjointTrialCount

/-! Disjoint capacitors on the filled surface produce an independent
trial span for the closed operator on the original cusped quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators InnerProductSpace

namespace WP.V5.Spectral.PlanarCutoffs

open WP.V5.Task2.CriticalMoving WP.V5.Stage1.FixedEnergy
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.FermiCollar.ApprovedClassical
open WP.V5.DenseSpectral

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- Closed-form control of the complete span, before projecting away the
constant eigenfunction. The diagonal energy sum uses the actual gradients. -/
theorem original_form_subspace_of_disjoint_gradients {k : ℕ}
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
    (u : Fin k → ActualPDE.Surface Δ → ℂ) (hu : ∀ i, MemLp (u i) 2 (ActualPDE.surfaceArea Δ))
    (hnz : ∀ i, (hu i).toLp (u i) ≠ 0)
    (hd : Pairwise (fun i j => Disjoint (tsupport (u i)) (tsupport (u j))))
    (gx gy : Fin k → Plane → ℂ) (hg : ∀ i, IsWeakGradient Δ (u i) (gx i) (gy i))
    (t : ℝ) (ht : 0 ≤ t)
    (hE : ∀ i, gradientEnergy Δ (gx i) (gy i) ≤ ENNReal.ofReal (t * ‖(hu i).toLp (u i)‖^2)) :
    ∃ V : Submodule ℂ (ActualPDE.L2Space Δ), FiniteDimensional ℂ V ∧ Module.finrank ℂ V = k ∧
      ∀ w ∈ V, ActualDualEnergy.energy Δ hG w ≤ ENNReal.ofReal (t * ‖w‖^2) := by
  let v (i : Fin k) := (hu i).toLp (u i)
  let J := Fintype.linearCombination ℂ v
  let V := LinearMap.range J
  have hOrth (i j : Fin k) (hij : i ≠ j) : inner ℂ (v i) (v j) = 0 :=
    inner_toLp_eq_zero_of_disjoint (u i) (u j) (hu i) (hu j) (hd hij)
  have hInd : LinearIndependent ℂ v := linearIndependent_of_ne_zero_of_inner_eq_zero hnz hOrth
  have hDim : Module.finrank ℂ V = k := by
    rw [LinearMap.finrank_range_of_inj hInd.fintypeLinearCombination_injective,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  refine ⟨V,LinearMap.finiteDimensional_range J,hDim,?_⟩
  rintro w ⟨a,rfl⟩
  let f (x : ActualPDE.Surface Δ) := ∑ i, a i * u i x
  have hF : (∑ i, (a i • u i : ActualPDE.Surface Δ → ℂ)) = f := by
    funext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,f]
  have hf : MemLp f 2 (ActualPDE.surfaceArea Δ) := by
    rw [←hF]
    exact memLp_finsetSum' Finset.univ (fun i _ => (hu i).const_smul (a i))
  have hSum : hf.toLp f = J a := by
    rw [show J a = ∑ i, a i • v i from Fintype.linearCombination_apply ℂ v a]
    apply Lp.ext
    refine hf.coeFn_toLp.trans ?_
    symm
    refine (Lp.coeFn_finsetSum Finset.univ (fun i => a i • v i)).trans ?_
    rw [←hF]
    apply eventuallyEq_sum
    intro i _
    exact (Lp.coeFn_smul (a i) (v i)).trans ((hu i).coeFn_toLp.const_smul (a i))
  have hNorm : ‖J a‖^2 = ∑ i, ‖a i‖^2 * ‖v i‖^2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), Fintype.linearCombination_apply]
    change (inner ℂ (∑ i, a i • v i) (∑ i, a i • v i)).re = _
    rw [diagonal_inner_sum v v a hOrth]
    exact Finset.sum_congr rfl (fun i _ => congrArg (‖a i‖^2 * ·)
      (inner_self_eq_norm_sq (𝕜 := ℂ) (v i)))
  rw [←hSum,actual_form_dictionary Δ hG]
  have h := actual_weak_energy_centered_disjoint_sum Δ u gx gy hg hd a 0
  simp only [sub_zero] at h
  refine h.trans ?_
  rw [hSum,hNorm,Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun i _ =>
    mul_nonneg ht (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul' le_rfl (hE i)).trans_eq (by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring)

end WP.V5.Spectral.PlanarCutoffs
