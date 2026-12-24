import Papers.WP.Proof.Spectral.ActualLaplacian.FiniteEigenspaces.CuspTailCover

/-! Raising an actual cofinite cusp atlas enlarges the required quotient
ball radius by at most the logarithm of the height factor. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Task2.CriticalMoving.Cusps

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (C : CuspAtlas Γ)

omit [IsCancelSMul Γ ℍ] in
/-- The complement of an actual quotient ball of logarithmic radius lies in
the original cusp strips at every prescribed cutoff below the height factor. -/
theorem quotient_ball_compl_subset_raised_cusp_strips (o : ℍ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Q : ℝ), 1 ≤ Q → ∀ Y : Fin C.count → ℝ,
      (∀ j, Y j ≤ Q * max (C.height j) 1) →
      (closedBall (OrbitSurface.projection Γ o) (D + Real.log Q))ᶜ ⊆
        ⋃ j, OrbitSurface.projection Γ ''
          ((fun z : ℍ => C.scaling j • z) '' horoballStrip 1 (Y j)) := by
  let A (j : Fin C.count) := max (C.height j) 1
  have hA (j : Fin C.count) : 0 < A j := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨K,hK,hCover⟩ := exists_compact_compl_subset_raised_cusp_strips Γ C A
  let b (j : Fin C.count) (x : Icc (0 : ℝ) 1) :=
    OrbitSurface.projection Γ (C.scaling j • upperPoint x.val ⟨A j,hA j⟩)
  have hb (j : Fin C.count) : IsCompact (range (b j)) := by
    apply isCompact_range
    apply (OrbitSurface.continuous_projection Γ).comp
    apply (continuous_const_smul (C.scaling j)).comp
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    change Continuous (fun x : Icc (0 : ℝ) 1 => (x.val : ℂ) + (A j : ℂ) * Complex.I)
    fun_prop
  have hBig := hK.union (isCompact_iUnion hb)
  obtain ⟨r,hr⟩ := hBig.isBounded.subset_closedBall (OrbitSurface.projection Γ o)
  let D := max 0 r
  have hD : 0 ≤ D := le_max_left _ _
  have hRD : r ≤ D := le_max_right _ _
  refine ⟨D,hD,fun Q hQ Y hY p hp => ?_⟩
  have hLog : 0 ≤ Real.log Q := Real.log_nonneg hQ
  have hpK : p ∉ K := by
    intro hk
    have h := mem_closedBall.mp (hr (Or.inl hk))
    exact hp (mem_closedBall.mpr (h.trans (by linarith only [hRD,hLog])))
  obtain ⟨j,z',⟨z,hz,rfl⟩,rfl⟩ := mem_iUnion.mp (hCover hpK)
  refine mem_iUnion.mpr ⟨j,C.scaling j • z,⟨z,⟨hz.1,?_⟩,rfl⟩,rfl⟩
  by_contra! hy
  let w := upperPoint z.re ⟨A j,hA j⟩
  have hw : OrbitSurface.projection Γ (C.scaling j • w) ∈ range (b j) :=
    ⟨⟨z.re,hz.1.1,hz.1.2.le⟩,rfl⟩
  have hWd : dist (OrbitSurface.projection Γ (C.scaling j • w))
      (OrbitSurface.projection Γ o) ≤ r :=
    mem_closedBall.mp (hr (Or.inr (mem_iUnion.mpr ⟨j,hw⟩)))
  have hVert : dist z w ≤ Real.log Q := by
    have hzw : z.re = w.re := by simp [w,upperPoint]
    have hyw : w.im = A j := by simp [w,upperPoint]
    have hBase : Real.log (A j) ≤ Real.log z.im := Real.log_le_log (hA j) hz.2.le
    have hLast := Real.log_le_log z.im_pos (hy.trans (hY j))
    rw [Real.log_mul (zero_lt_one.trans_le hQ).ne' (hA j).ne'] at hLast
    rw [UpperHalfPlane.dist_of_re_eq hzw, hyw, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hBase)]
    linarith only [hLast]
  have hProj := OrbitSurface.dist_projection_le Γ (C.scaling j • z) (C.scaling j • w)
  rw [(isometry_smul ℍ (C.scaling j)).dist_eq] at hProj
  apply hp
  apply mem_closedBall.mpr
  have hTri := dist_triangle (OrbitSurface.projection Γ (C.scaling j • z))
    (OrbitSurface.projection Γ (C.scaling j • w)) (OrbitSurface.projection Γ o)
  linarith only [hTri,hProj,hVert,hWd,hRD]

end WP.V5.Task2.CriticalMoving.Cusps
