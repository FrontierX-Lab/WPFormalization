import Papers.WP.Proof.Spectral.RegularizedHeatSource.PositiveLocalAverages
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Continuous physical kernels are recovered on their diagonal by
the same shrinking positive compact tests in both arguments. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.Stage1.RegularizedHeat

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ]

/-- The literal iterated pairing of two compact real tests against a
continuous kernel on the original locally finite measure space. -/
def compactKernelPairing (K : X→X→ℝ) (a b : X→ℝ) : ℝ :=
  ∫ y, a y*(∫ z, K y z*b z ∂μ) ∂μ

private theorem compact_kernel_row_continuous (K : X→X→ℝ)
    (hK : Continuous (Function.uncurry K)) (a : X→ℝ) (hA : Continuous a)
    (hComp : HasCompactSupport a) :
    Continuous (fun y => ∫ z, K y z*a z ∂μ) := by
  rw [←continuousOn_univ]
  apply continuousOn_integral_of_compact_support (k := tsupport a) hComp
  · exact (hK.mul (hA.comp continuous_snd)).continuousOn
  · intro y z _ hz
    rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]

/-- The two independent shrinking local tests converge to the genuine
diagonal value of the continuous kernel. -/
theorem positive_local_double_test_tendsto_diagonal
    (K : X→X→ℝ) (hK : Continuous (Function.uncurry K)) (x : X)
    (ρ : ℕ→X→ℝ) (hρ : ∀ n, Continuous (ρ n)) (hComp : ∀ n, HasCompactSupport (ρ n))
    (hNon : ∀ n y, 0≤ρ n y) (hOne : ∀ n, (∫ y,ρ n y ∂μ)=1)
    (δ : ℕ→ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hSupp : ∀ n, Function.support (ρ n) ⊆ Metric.ball x (δ n)) :
    Tendsto (fun p : ℕ×ℕ => compactKernelPairing μ K (ρ p.1) (ρ p.2))
      atTop (𝓝 (K x x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,hClose⟩ := Metric.continuousAt_iff.mp (hK.continuousAt (x:=(x,x))) (ε/2) (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.mp hδ).2 d hd)
  refine eventually_atTop.mpr ⟨(N,N),?_⟩
  rintro ⟨n,m⟩ ⟨hn,hm⟩
  have hI (j : ℕ) : Integrable (ρ j) μ := (hρ j).integrable_of_hasCompactSupport (hComp j)
  let G (y : X) := ∫ z,K y z*ρ m z ∂μ
  have hG : Continuous G := compact_kernel_row_continuous μ K hK (ρ m) (hρ m) (hComp m)
  have hRow (y : X) : Integrable (fun z => K y z*ρ m z) μ := by
    apply ((hK.comp (continuous_const.prodMk continuous_id)).mul (hρ m)).integrable_of_hasCompactSupport
    apply (hComp m).mono'
    intro z hz
    exact subset_tsupport _ (fun he => hz (by simp [he]))
  have hRowNorm (y : X) (hy : y∈Metric.ball x (δ n)) : ‖G y-K x x‖≤ε/2 := by
    rw [←show (∫ z,K x x*ρ m z ∂μ)=K x x from by rw [integral_const_mul,hOne m,mul_one]]
    rw [←integral_sub (hRow y) ((hI m).const_mul _)]
    have hB (z : X) : ‖K y z*ρ m z-K x x*ρ m z‖≤(ε/2)*ρ m z := by
      by_cases hz : ρ m z=0
      · simp [hz]
      have hz' := hSupp m hz
      have hPair : dist (y,z) (x,x)<d := by
        rw [Prod.dist_eq,max_lt_iff]
        exact ⟨hy.trans (hN n hn),hz'.trans (hN m hm)⟩
      have hNear := hClose hPair
      rw [dist_eq_norm] at hNear
      rw [←sub_mul,norm_mul,Real.norm_of_nonneg (hNon m z)]
      exact mul_le_mul_of_nonneg_right hNear.le (hNon m z)
    have h := norm_integral_le_of_norm_le ((hI m).const_mul (ε/2)) (ae_of_all _ hB)
    rwa [integral_const_mul,hOne m,mul_one] at h
  have hOuter : Integrable (fun y => ρ n y*G y) μ := by
    apply ((hρ n).mul hG).integrable_of_hasCompactSupport
    apply (hComp n).mono'
    intro y hy
    exact subset_tsupport _ (fun he => hy (by simp [he]))
  change dist (∫ y,ρ n y*G y ∂μ) (K x x)<ε
  rw [dist_eq_norm,←show (∫ y,ρ n y*K x x ∂μ)=K x x from by
    simp_rw [mul_comm _ (K x x)]; rw [integral_const_mul,hOne n,mul_one],
    ←integral_sub hOuter ((hI n).mul_const _)]
  have hOutB (y : X) : ‖ρ n y*G y-ρ n y*K x x‖≤(ε/2)*ρ n y := by
    by_cases hy : ρ n y=0
    · simp [hy]
    rw [←mul_sub,norm_mul,Real.norm_of_nonneg (hNon n y),mul_comm]
    exact mul_le_mul_of_nonneg_right (hRowNorm y (hSupp n hy)) (hNon n y)
  have h := norm_integral_le_of_norm_le ((hI n).const_mul (ε/2)) (ae_of_all _ hOutB)
  rw [integral_const_mul,hOne n,mul_one] at h
  exact h.trans_lt (half_lt_self hε)

end WP.V5.Stage1.RegularizedHeat
