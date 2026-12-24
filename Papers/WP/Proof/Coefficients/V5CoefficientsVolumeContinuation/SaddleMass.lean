import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.BoundedBoundaries
import Papers.WP.Proof.Coefficients.V5CoefficientsVolume.PositiveVolumes
import Papers.WP.Proof.Volumes.BoundarySaddle
import Papers.WP.Proof.Marked.ExternalBoundaryDensityContinuity

set_option maxHeartbeats 4000000
noncomputable section
universe u v
namespace WP.V5.CoefficientsVolume.Continuation
open Set Filter WP.External WP.Task2.CoefficientsWindows WP.BoundaryConvolution
open scoped Topology

lemma densityY_at_nonnegative_saddle (g p k : ℕ) (hg : 2≤g)
    (x : ℝ) (hx : x∈Ico (0:ℝ) xCritical)
    (hsaddle : (complexity g p:ℝ)*Psi x=k) :
    densityY (2*(k:ℝ)/(complexity g p:ℝ))=inverseY x := by
  have hh : 0<(complexity g p:ℝ) := by exact_mod_cast (show 0<complexity g p by unfold complexity;omega)
  have hden := Analysis.densityY_spec (2*(k:ℝ)/(complexity g p:ℝ))
    (div_nonneg (by positivity) hh.le)
  have hY := (inverseY_branch x hx).1
  apply Analysis.density_strictMonoOn.injOn hden.1 hY
  rw [hden.2]
  have he : (k:ℝ)/(complexity g p:ℝ)=Psi x := by rw [←hsaddle];field_simp
  calc
    _=2*((k:ℝ)/(complexity g p:ℝ)) := by ring
    _=2*Psi x := by rw [he]
    _=density (inverseY x) := by unfold Psi;ring

lemma exact_center_power_nonzero (g p k : ℕ) (x : ℝ)
    (hsaddle : (complexity g p:ℝ)*Psi x=k) : x^k≠0 := by
  by_cases hx : x=0
  · subst x
    rw [Analysis.Psi_zero_value,mul_zero] at hsaddle
    have hk : k=0 := by exact_mod_cast hsaddle.symm
    simp only [hk,pow_zero,ne_eq,one_ne_zero,not_false_eq_true]
  · exact pow_ne_zero _ hx

lemma geometric_mass_factorization (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (g p k : ℕ) (hg : 2≤g) (hp : 1≤p) (L : Fin p→ℝ) (hL : ∀ i,0≤L i)
    (x : ℝ) (hx : x∈Ico (0:ℝ) xCritical)
    (hsaddle : (complexity g p:ℝ)*Psi x=k) (Y : ℝ) :
    geometricBoundaryCoefficientMass P G g p L x k/geometricCuspCoefficientMass P G g p x k =
      (wpVolume G g (p+k) (extendBoundaryLengths (p+k) L)/
        (cuspVolume G g (p+k)*∏ i,boundaryFactor Y (L i))) /
      ((geometricBoundaryGenerating P G g p L x).re/
        ((iteratedDeriv p (Phi P g) x).re*∏ i,boundaryFactor (inverseY x) (L i))) *
      ((∏ i,boundaryFactor Y (L i))/(∏ i,boundaryFactor (inverseY x) (L i))) := by
  have hs : Stable g p := by unfold Stable;omega
  have hsn : Stable g (p+k) := by unfold Stable;omega
  have hv := (actual_cusp_volume_positive P G g (p+k) hsn (by omega)).ne'
  have hF := (markedF_positive_cusp_weight P g p hp hs x hx).ne'
  have hnorm : ‖(x:ℂ)‖<xCritical := by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2
  have hG : (geometricBoundaryGenerating P G g p L x).re≠0 := by
    rw [geometric_boundary_generating_eq P G g p hg hp L hL _ hnorm]
    exact (boundaryG_real_pos P g p hp hs L x hx).ne'
  have hY : (∏ i,boundaryFactor Y (L i))≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (boundaryFactor_pos _ _).ne')
  have hZ : (∏ i,boundaryFactor (inverseY x) (L i))≠0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (boundaryFactor_pos _ _).ne')
  have hpow := exact_center_power_nonzero g p k x hsaddle
  have hD : (2*Real.pi^2:ℝ)^(dimension g (p+k))≠0 := by positivity
  have hfac : (k.factorial:ℝ)≠0 := by positivity
  change (iteratedDeriv p (Phi P g) x).re≠0 at hF
  unfold geometricBoundaryCoefficientMass geometricCuspCoefficientMass
  field_simp

theorem geometric_boundary_saddle_mass_ratio_proof (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (p : ℕ) (hp : 1≤p)
    (L₀ : ℝ) (hL₀ : 0≤L₀) (gs ks : ℕ→ℕ) (xs : ℕ→ℝ)
    (Ls : ℕ→Fin p→ℝ) (hg : Tendsto gs atTop atTop)
    (hx : ∀ j,xs j∈Ico (0:ℝ) xCritical)
    (hsaddle : ∀ j,(complexity (gs j) p:ℝ)*Psi (xs j)=ks j)
    (hL : ∀ j i,Ls j i∈Icc (0:ℝ) L₀) :
    Tendsto (fun j => geometricBoundaryCoefficientMass P G (gs j) p (Ls j) (xs j) (ks j)/
      geometricCuspCoefficientMass P G (gs j) p (xs j) (ks j)) atTop (𝓝 1) := by
  let A : ℕ→ℝ := fun j => wpVolume G (gs j) (p+ks j) (extendBoundaryLengths (p+ks j) (Ls j))/
    (cuspVolume G (gs j) (p+ks j)*∏ i,boundaryFactor (densityY (((p+ks j:ℕ):ℝ)/(gs j))) (Ls j i))
  let B : ℕ→ℝ := fun j => (geometricBoundaryGenerating P G (gs j) p (Ls j) (xs j)).re/
    ((iteratedDeriv p (Phi P (gs j)) (xs j)).re*∏ i,boundaryFactor (inverseY (xs j)) (Ls j i))
  let C : ℕ→ℝ := fun j => (∏ i,boundaryFactor (densityY (((p+ks j:ℕ):ℝ)/(gs j))) (Ls j i))/
    (∏ i,boundaryFactor (inverseY (xs j)) (Ls j i))
  have hA : Tendsto A atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨g₀,hg₀,hbound⟩ := geometric_bounded_boundaries_proof P G p hp L₀ hL₀ (ε/2) (by positivity)
    filter_upwards [hg.eventually_ge_atTop g₀] with j hj
    exact (show |A j-1|≤ε/2 from hbound (gs j) hj (p+ks j) (by omega) (Ls j) (hL j)).trans_lt (by linarith)
  have hB : Tendsto B atTop (𝓝 1) := by
    obtain ⟨D,hD,hbound⟩ := boundaryG_uniform_real_axis P p hp L₀ hL₀
    apply real_tendsto_of_abs_error B (fun j => D/(gs j:ℝ)) 1
    · have htD : Tendsto (fun g : ℕ => D/(g:ℝ)) atTop (𝓝 0) := by
        simpa only [div_eq_mul_inv,mul_zero] using inverse_genus_tendsto_zero.const_mul D
      exact htD.comp hg
    · filter_upwards [hg.eventually_ge_atTop 2] with j hj
      have hn : ‖(xs j:ℂ)‖<xCritical := by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hx j).1] using (hx j).2
      dsimp only [B]
      rw [geometric_boundary_generating_eq P G (gs j) p hj hp (Ls j) (fun i => (hL j i).1) _ hn]
      exact hbound (gs j) (by omega) (xs j) (hx j) (Ls j) (hL j)
  have hC : Tendsto C atTop (𝓝 1) := by
    have hh := (boundaryFactor_product_density_shift_tendsto p L₀ gs (fun j => p+ks j) Ls hg
      (fun j => by omega) hL).inv₀ (by norm_num : (1:ℝ)≠0)
    simp only [inv_one] at hh
    apply hh.congr'
    filter_upwards [hg.eventually_ge_atTop 2] with j hj
    have he : densityY (2*(((p+ks j:ℕ):ℝ)-p)/(2*(gs j:ℝ)-2+p))=inverseY (xs j) := by
      rw [Nat.add_comm p (ks j),←boundary_effective_density_eq (gs j) p (ks j) hj]
      exact densityY_at_nonnegative_saddle (gs j) p (ks j) hj (xs j) (hx j) (hsaddle j)
    dsimp only [C]
    rw [he]
    exact inv_div _ _
  have hh := (hA.div hB (by norm_num : (1:ℝ)≠0)).mul hC
  norm_num only [div_self (by norm_num : (1:ℝ)≠0),one_mul] at hh
  apply hh.congr'
  filter_upwards [hg.eventually_ge_atTop 2] with j hj
  exact (geometric_mass_factorization P G (gs j) p (ks j) hj hp (Ls j) (fun i => (hL j i).1)
    (xs j) (hx j) (hsaddle j) (densityY (((p+ks j:ℕ):ℝ)/(gs j)))).symm

end WP.V5.CoefficientsVolume.Continuation
