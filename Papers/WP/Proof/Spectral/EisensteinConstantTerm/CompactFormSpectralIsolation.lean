import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CompactFormShift
import Mathlib.Topology.MetricSpace.Sequences

/-! Nonzero spectral values of the compact self-adjoint form mass operator
are isolated. Compactness rules out accumulation of unit eigenvectors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Filter Set Metric Module.End
open scoped Topology InnerProductSpace

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] [CompleteSpace D]

theorem compact_selfAdjoint_nonzero_spectrum_isolated
    (B : D →L[ℂ] D) (hB : IsCompactOperator B) (hSymm : B.toLinearMap.IsSymmetric)
    (x : ℂ) (hx : x ≠ 0) :
    ∃ ε>0, ∀ y∈spectrum ℂ B, dist y x<ε → y=x := by
  by_contra! h
  let S := spectrum ℂ B \ ({x,0} : Set ℂ)
  have hC : x∈closure S := by
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    have hX : 0 < dist x 0 := dist_pos.mpr hx
    obtain ⟨y,hy,hY,hNe⟩ := h (min δ (dist x 0)) (lt_min hδ hX)
    have hy0 : y ≠ 0 := by
      intro he
      subst y
      rw [dist_comm] at hY
      exact (not_lt_of_ge (min_le_right _ _)) hY
    refine ⟨y,⟨hy,?_⟩,?_⟩
    · simpa [hNe,hy0]
    · simpa only [dist_comm x y] using hY.trans_le (min_le_left _ _)
  obtain ⟨a,ha,hA⟩ := mem_closure_iff_seq_limit.mp hC
  have hV (n : ℕ) : ∃ v : D, v∈eigenspace B.toLinearMap (a n) ∧ ‖v‖=1 := by
    have ha0 : a n ≠ 0 := fun he => (ha n).2 (Or.inr he)
    have hEigen := (hB.hasEigenvalue_iff_mem_spectrum ha0).mpr (ha n).1
    obtain ⟨v,hv,hv0⟩ := hEigen.exists_hasEigenvector
    let c : ℂ := (‖v‖⁻¹ : ℝ)
    refine ⟨c • v,(eigenspace B.toLinearMap (a n)).smul_mem c hv,?_⟩
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg v))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)
  choose v hv hNorm using hV
  have hBV (n : ℕ) : B (v n) = a n • v n := mem_eigenspace_iff.mp (hv n)
  obtain ⟨K,hK,hK'⟩ := hB.image_closedBall_subset_compact 1
  have hM (n : ℕ) : B (v n) ∈ K := hK' ⟨v n,by simp [hNorm n],rfl⟩
  obtain ⟨w,_,φ,hφ,hW⟩ := hK.tendsto_subseq (x := fun n => B (v n)) hM
  have hAφ := hA.comp hφ.tendsto_atTop
  have hVφ : Tendsto (fun n => v (φ n)) atTop (𝓝 (x⁻¹ • w)) := by
    have hT := ((continuousAt_inv₀ hx).tendsto.comp hAφ).smul hW
    refine hT.congr' (Eventually.of_forall fun n => ?_)
    change (a (φ n))⁻¹ • B (v (φ n)) = v (φ n)
    rw [hBV,smul_smul,inv_mul_cancel₀ (fun he => (ha (φ n)).2 (Or.inr he)),one_smul]
  let u := x⁻¹ • w
  have hUnit : Tendsto (fun n => ‖v (φ n)‖) atTop (𝓝 1) := by
    simp_rw [hNorm]
    exact tendsto_const_nhds
  have hU : ‖u‖=1 := tendsto_nhds_unique hVφ.norm hUnit
  have hOrth (k : ℕ) : ⟪v k,u⟫_ℂ = 0 := by
    have hNe : x ≠ a k := fun he => (ha k).2 (Or.inl he.symm)
    have hFar : ∀ᶠ n in atTop, a (φ n) ≠ a k :=
      hAφ.eventually ((isClosed_singleton (x := a k)).isOpen_compl.mem_nhds hNe)
    have hInner : (fun n => ⟪v k,v (φ n)⟫_ℂ) =ᶠ[atTop] (fun _ => (0:ℂ)) :=
      hFar.mono fun n hn => hSymm.orthogonalFamily_eigenspaces hn.symm ⟨v k,hv k⟩ ⟨v (φ n),hv (φ n)⟩
    have hC : Continuous (fun q : D => ⟪v k,q⟫_ℂ) := continuous_const.inner continuous_id
    have hLim : Tendsto (fun n => ⟪v k,v (φ n)⟫_ℂ) atTop (𝓝 ⟪v k,u⟫_ℂ) :=
      (hC.tendsto u).comp hVφ
    exact tendsto_nhds_unique hLim (tendsto_const_nhds.congr' hInner.symm)
  have hZero : ⟪u,u⟫_ℂ=0 := by
    have hC : Continuous (fun q : D => ⟪q,u⟫_ℂ) := continuous_id.inner continuous_const
    have hLim : Tendsto (fun n => ⟪v (φ n),u⟫_ℂ) atTop (𝓝 ⟪u,u⟫_ℂ) :=
      (hC.tendsto u).comp hVφ
    have hEvery : Tendsto (fun n => ⟪v (φ n),u⟫_ℂ) atTop (𝓝 0) := by
      simp_rw [hOrth]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hLim hEvery
  have hu0 : u=0 := inner_self_eq_zero.mp hZero
  simp [hu0] at hU

#print axioms compact_selfAdjoint_nonzero_spectrum_isolated

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
