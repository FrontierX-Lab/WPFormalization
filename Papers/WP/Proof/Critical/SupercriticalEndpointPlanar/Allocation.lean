import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.VolumeExchange
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.PlanarCoefficients

/-! The zero-length endpoint prefactor for each planar cusp allocation. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.EndpointPlanar
open Set WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.V5.CompetingCuts

/-- The scalar planar cusp-allocation bound at the original residual saddle.
The actual parent deficit supplies the factor from all genus exchanges. -/
theorem planar_allocation_endpoint_uniform (P : PsiTheory) :
    ∃ A K : ℝ, 0 < A ∧ 2 ≤ K ∧ ∃ g₀ : ℕ, 4 ≤ g₀ ∧
      ∀ g n r : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → 2 ≤ r → 2*r ≤ g →
      let G := g-r+1
      let N := n+2*r-2
      let x := primitiveSaddleX G N
      x ∈ Ioo (0:ℝ) xCritical ∧ ∀ a : ℕ, a ≤ n → 3 ≤ a+r →
      (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P G (n-a+r)/volumeModel P g n ≤
        (3/(2*Real.pi^2))*(A*Real.sqrt (denseEpsilon g n))^(r-1)*
          realCoeff (iteratedDeriv r (Phi P 0)) a * x^(a+r-2)/((n:ℝ)+(r:ℝ))^(r-2) := by
  obtain ⟨A,K,hA,hK,g₁,hg₁,hExchange⟩ := planar_volume_exchange_uniform P
  obtain ⟨H,hH,hRatio⟩ := primitive_coefficient_ratio P
  refine ⟨A,K,hA,hK,max g₁ (2*(Nat.ceil H+2)),
    hg₁.trans (le_max_left _ _),?_⟩
  intro g n r hg hng hr hrg
  dsimp only
  let G := g-r+1
  let N := n+2*r-2
  let x := primitiveSaddleX G N
  have hgA : g₁ ≤ g := (le_max_left _ _).trans hg
  have hgB : 2*(Nat.ceil H+2) ≤ g := (le_max_right _ _).trans hg
  have hG : Nat.ceil H+2 ≤ G := by dsimp [G];omega
  have hG1 : 1 ≤ G := by omega
  have hgn : g ≤ n := by
    have hr : (g:ℝ) ≤ n := (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith : 1 ≤ K)).trans hng
    exact_mod_cast hr
  have hN : n ≤ N := by dsimp [N];omega
  have hn : 2 ≤ n := by omega
  have hsize : H ≤ min (2*(G:ℝ)-1) ((N-1:ℕ):ℝ) := by
    have hc := Nat.le_ceil H
    have hGc : (Nat.ceil H:ℝ)+2 ≤ (G:ℝ) := by exact_mod_cast hG
    have hNc : (Nat.ceil H:ℝ) ≤ ((N-1:ℕ):ℝ) := by exact_mod_cast (show Nat.ceil H ≤ N-1 by omega)
    exact le_min (by linarith) (hc.trans hNc)
  have hRat := hRatio G N hG1 hsize
  have hx : x ∈ Ioo (0:ℝ) xCritical := hRat.1
  refine ⟨hx,?_⟩
  intro a ha hst
  have hshift : a+r-2 ≤ N-1 := by dsimp [N];omega
  have hindex : N-1-(a+r-2)=n-a+r-1 := by dsimp [N];omega
  have hCoeff := hRat.2.2 (a+r-2) hshift
  rw [hindex] at hCoeff
  have hAlloc := planar_cusp_allocation_le P G n a r hG1 hn ha hr hst x hx.1.le
    (by simpa only [show N-1=n+2*r-3 by dsimp [N];omega] using hCoeff)
  have hContraction := hExchange g n (r-1) hgA hng (by omega)
  rw [show g-(r-1)=G by dsimp [G];omega,show n+2*(r-1)=N by dsimp [N];omega] at hContraction
  have hGVolume : 0 < volumeModel P G N :=
    diagonal_volume_pos_nonempty P G N (by omega) (by unfold Stable;omega)
  have hParent : 0 < volumeModel P g n :=
    diagonal_volume_pos_nonempty P g n (by omega) (by unfold Stable;omega)
  have hrel : volumeModel P G N/volumeModel P g n ≤
      (A*Real.sqrt (denseEpsilon g n))^(r-1) := (div_le_iff₀ hParent).mpr hContraction
  have hNum : 0 ≤ (n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P G (n-a+r) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (volumeModel_nonneg_nonempty P 0 (a+r) (by omega)))
      (volumeModel_nonneg_nonempty P G (n-a+r) (by omega))
  let b := (3/(2*Real.pi^2))*realCoeff (iteratedDeriv r (Phi P 0)) a *
    x^(a+r-2)/((n:ℝ)+(r:ℝ))^(r-2)
  have hb : 0 ≤ b := (div_nonneg hNum hGVolume.le).trans hAlloc
  calc
    _ = ((n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P G (n-a+r)/volumeModel P G N)*
        (volumeModel P G N/volumeModel P g n) := by field_simp [hGVolume.ne'] <;> rfl
    _ ≤ b*((A*Real.sqrt (denseEpsilon g n))^(r-1)) :=
      mul_le_mul hAlloc hrel (div_nonneg hGVolume.le hParent.le) hb
    _ = _ := by dsimp [b];ring

end WP.V5.EndpointPlanar
