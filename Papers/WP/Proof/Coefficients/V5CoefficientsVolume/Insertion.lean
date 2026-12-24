import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.GeometricGenerating
import Papers.WP.Proof.Marked.ExternalStringSeries
import Papers.WP.Proof.Volumes.BoundaryConvolutionIdentification
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume
open Set Filter WP.External WP.Task2.CoefficientsWindows WP.BoundaryConvolution
open scoped Topology

lemma insertion_double_sum (P : PsiTheory) (g p : ℕ) (hg : 2≤g) (hp : 1≤p)
    (L : Fin p → ℝ) (Y : ℝ) (hY : Y∈Ico 0 y₀) :
    normalizedBoundaryInsertion P g p L Y =
      stringBoundaryAmplitude P g (fun i => lengthTime (L i)) 0 Y /
        shifted P g (List.replicate p 0) Y := by
  have hs : Stable g p := by unfold Stable;omega
  let t : Fin p → ℝ := fun i => lengthTime (L i)
  have ht (i : Fin p) : 0≤t i := div_nonneg (sq_nonneg _) (by positivity)
  let f : (Fin p→ℕ) × (Fin p→ℕ) → ℝ := fun ba =>
    profile P g (List.ofFn ba.1) Y * boundaryInsertionTerm t Y ba.2 ba.1
  have hin (b : Fin p→ℕ) : HasSum (fun a => f (b,a))
      (profile P g (List.ofFn b) Y * boundaryProfileWeight t Y b) :=
    (boundaryInsertionTerm_hasSum p t ht Y hY b).mul_left _
  have hn : 0≤f := by
    intro ba
    apply mul_nonneg
    · exact (profile_monotone P g (List.ofFn ba.1) (by simpa using hs) 0
        (by simpa only [List.length_ofFn] using (show 0<p by omega)) Y ⟨hY.1,hY.2.le⟩).2.1
    · apply Finset.prod_nonneg
      intro i _
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (pow_nonneg (ht i) _) (pow_nonneg hY.1 _))
          (pow_nonneg (r_pos Y hY).le _)
      · positivity
  have hout := stringBoundaryAmplitude_ratio_hasSum P g hp hs t Y hY
  have hf : Summable f := (summable_prod_of_nonneg hn).2 ⟨fun b => (hin b).summable,by
    convert hout.summable using 1
    funext b
    exact (hin b).tsum_eq⟩
  have hsum : (∑' ba,f ba)=stringBoundaryAmplitude P g t 0 Y /
      shifted P g (List.replicate p 0) Y := by
    rw [hf.tsum_prod]
    simp_rw [(hin _).tsum_eq]
    exact hout.tsum_eq
  rw [←hsum,←(Equiv.prodComm (Fin p→ℕ) (Fin p→ℕ)).tsum_eq f]
  apply tsum_congr
  intro ab
  simp only [f,boundaryDoubleWeight,boundaryInsertionTerm,t,lengthTime]
  rw [←(stationary_root Y hY).2.2.2]
  rfl

lemma boundary_weight_subcritical {p : ℕ} (L : Fin p → ℝ) (Y : ℝ)
    (hY : Y∈Ico 0 y₀) (ab : (Fin p→ℕ)×(Fin p→ℕ)) :
    boundaryDoubleWeight L Y ab=boundaryInsertionTerm (fun i => lengthTime (L i)) Y ab.1 ab.2 := by
  unfold boundaryDoubleWeight boundaryInsertionTerm lengthTime
  rw [←(stationary_root Y hY).2.2.2]

lemma boundary_weight_critical_root : 2*Delta y₀=0 := by simp [Delta,T]

theorem geometric_boundary_insertion_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (g p : ℕ) (hg : 2≤g) (hp : 1≤p)
    (L : Fin p → ℝ) (hL : ∀ i, 0≤L i) (Y : ℝ) (hY : Y∈Ico 0 y₀) :
    (geometricBoundaryGenerating P G g p L (XR Y)).re /
        (iteratedDeriv p (Phi P g) (XR Y)).re =
      normalizedBoundaryInsertion P g p L Y := by
  have hs : Stable g p := by unfold Stable;omega
  have hx : XR Y∈Ico (0:ℝ) xCritical := ⟨XR_nonneg_interior Y hY,
    XR_strictMonoOn hY.2.le (by simp) hY.2⟩
  have hy : inverseY (XR Y)=Y := Analysis.inverseY_eq_of_root (XR Y) Y hY.2.le rfl
  have hnorm : ‖((XR Y:ℝ):ℂ)‖<xCritical := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  rw [geometric_boundary_generating_eq P G g p hg hp L hL _ hnorm,
    boundaryG_ofReal P g p hp hs L (XR Y) hx,
    PositiveConvolution.Phi_iteratedDeriv_ofReal P g p hs (XR Y) hx,
    Complex.ofReal_re,Complex.ofReal_re,hy]
  exact (insertion_double_sum P g p hg hp L Y hY).symm

end WP.V5.CoefficientsVolume
