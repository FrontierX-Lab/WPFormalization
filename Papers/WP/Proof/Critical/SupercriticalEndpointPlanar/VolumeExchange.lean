import Papers.WP.Proof.Critical.SupercriticalEndpointPlanar.Saddle
import Papers.WP.Proof.Volumes.VolumeRatiosGenus
import Papers.WP.Proof.Analysis.CriticalParameterAsymptotics

noncomputable section
set_option autoImplicit false
namespace WP.V5.EndpointPlanar
open Set Filter WP.Analysis WP.V5.DenseGeometry
open scoped Topology

/-- The single high-density genus exchange from Theorem 1.3, written
as an upper bound in the direction used in Q.1. -/
theorem volume_exchange_upper (P : PsiTheory) :
    ∃ A K : ℝ, 0 < A ∧ 2 ≤ K ∧ ∃ g₀ : ℕ, 2 ≤ g₀ ∧
      ∀ g n : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n →
      volumeModel P (g-1) (n+2) ≤
        A*Real.sqrt ((g:ℝ)/(n:ℝ))*volumeModel P g n := by
  let c : ℝ := Real.pi^2/(3*Real.sqrt 5*(2*Real.sqrt y₀))
  have hc : 0 < c := by
    have hy := y₀_pos
    dsimp [c]
    positivity
  have hlim : Tendsto (fun l : ℝ => profileB l/(c*Real.sqrt l)) atTop (𝓝 1) :=
    profileB_critical_equivalence
  obtain ⟨K,hprof⟩ := eventually_atTop.mp
    (hlim.eventually_const_lt (by norm_num : (1/2:ℝ) < 1))
  obtain ⟨B,hB,G,hRatio⟩ := volume_ratios_genus_all_cusps P
  let g₀ : ℕ := max 2 (max G (Nat.ceil (2*B)))
  have hg₀ : 2 ≤ g₀ := le_max_left _ _
  refine ⟨4/c,max 2 K,div_pos (by norm_num) hc,le_max_left _ _,g₀,hg₀,?_⟩
  intro g n hg hng
  have hg2 : 2 ≤ g := hg₀.trans hg
  have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg2
  have hgp : 0 < (g:ℝ) := by linarith
  have hTwo : 2*(g:ℝ) ≤ max 2 K*(g:ℝ) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hgp.le
  have hnR : (2:ℝ) ≤ n := by linarith [hTwo]
  have hn2 : 2 ≤ n := by exact_mod_cast hnR
  let l := (n:ℝ)/(g:ℝ)
  have hl : 0 < l := div_pos (by linarith) hgp
  have hKl : K ≤ l := (le_div_iff₀ hgp).mpr
    ((mul_le_mul_of_nonneg_right (le_max_right _ _) hgp.le).trans hng)
  have hlo := (lt_div_iff₀ (show 0 < c*Real.sqrt l by positivity)).mp (hprof l hKl)
  have hp : 0 < profileB l := volume_profile_B_pos l hl.le
  have hG : G ≤ g := (le_max_left G (Nat.ceil (2*B))).trans ((le_max_right 2 _).trans hg)
  have hceil : Nat.ceil (2*B) ≤ g := (le_max_right G (Nat.ceil (2*B))).trans ((le_max_right 2 _).trans hg)
  have hgr : 2*B ≤ (g:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have hsmall : B/(g:ℝ) ≤ 1/2 := (div_le_iff₀ hgp).mpr (by linarith)
  have he := (abs_le.mp ((hRatio g hG n).trans hsmall)).1
  change -(1/2:ℝ) ≤ volumeModel P g n/volumeModel P (g-1) (n+2)/profileB l-1 at he
  have hw := (le_div_iff₀ hp).mp (show (1/2:ℝ) ≤
    volumeModel P g n/volumeModel P (g-1) (n+2)/profileB l by linarith)
  have hq : 0 < volumeModel P (g-1) (n+2) :=
    diagonal_volume_pos_nonempty P (g-1) (n+2) (by omega) (by unfold Stable;omega)
  have hbase : (c/4)*Real.sqrt l*volumeModel P (g-1) (n+2) ≤ volumeModel P g n := by
    apply (le_div_iff₀ hq).mp
    nlinarith only [hlo,hw]
  have hs : Real.sqrt ((g:ℝ)/(n:ℝ))*Real.sqrt l=1 := by
    rw [← Real.sqrt_mul (div_nonneg hgp.le (by linarith : 0 ≤ (n:ℝ)))]
    have ht : (g:ℝ)/(n:ℝ)*l=1 := by dsimp [l];field_simp [hgp.ne',show (n:ℝ) ≠ 0 by linarith]
    rw [ht,Real.sqrt_one]
  calc
    _ = (4/c*Real.sqrt ((g:ℝ)/(n:ℝ)))*((c/4)*Real.sqrt l*volumeModel P (g-1) (n+2)) := by
      calc
        _ = (4/c*(c/4))*(Real.sqrt ((g:ℝ)/(n:ℝ))*Real.sqrt l)*volumeModel P (g-1) (n+2) := by
          rw [hs]
          field_simp [hc.ne']
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbase (by positivity)

/-- Q.1's product of genus exchanges along the entire half-genus range.
Only upper bounds are multiplied, and the factor uses the parent saddle's
actual deficit uniformly for all intermediate genera. -/
theorem planar_volume_exchange_uniform (P : PsiTheory) :
    ∃ A K : ℝ, 0 < A ∧ 2 ≤ K ∧ ∃ g₀ : ℕ, 4 ≤ g₀ ∧
      ∀ g n k : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → 2*k ≤ g →
        volumeModel P (g-k) (n+2*k) ≤
          (A*Real.sqrt (denseEpsilon g n))^k*volumeModel P g n := by
  obtain ⟨A,K,hA,hK,G,hG,hex⟩ := volume_exchange_upper P
  obtain ⟨M,hM,hεData⟩ := dense_epsilon_uniform
  refine ⟨A,max K M,hA,hK.trans (le_max_left _ _),2*G,by omega,?_⟩
  intro g n k hg hng hk
  obtain ⟨hn,_,hε,_,hεn,_⟩ := hεData g n (by omega)
    ((mul_le_mul_of_nonneg_right (le_max_right K M) (Nat.cast_nonneg _)).trans hng)
  induction k with
  | zero => simp
  | succ k ih =>
    let t := g-k
    let q := n+2*k
    have ht : G ≤ t := by dsimp [t];omega
    have htg : t ≤ g := Nat.sub_le _ _
    have hnq : n ≤ q := by dsimp [q];omega
    have hKq : K*(t:ℝ) ≤ q := by
      calc
        _ ≤ K*(g:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast htg) (by linarith)
        _ ≤ max K M*(g:ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)
        _ ≤ n := hng
        _ ≤ q := by exact_mod_cast hnq
    have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hδε : (t:ℝ)/(q:ℝ) ≤ denseEpsilon g n := (div_le_iff₀ hq).mpr <| calc
      _ ≤ (g:ℝ) := by exact_mod_cast htg
      _ ≤ denseEpsilon g n*(n:ℝ) := hεn
      _ ≤ denseEpsilon g n*(q:ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hnq) hε.le
    have hV : 0 ≤ volumeModel P t q := volumeModel_nonneg_nonempty P t q (by omega)
    have hstep := hex t q ht hKq
    have hIH := ih (by omega)
    rw [show g-(k+1)=t-1 by dsimp [t];omega,show n+2*(k+1)=q+2 by dsimp [q];omega]
    calc
      _ ≤ A*Real.sqrt ((t:ℝ)/(q:ℝ))*volumeModel P t q := hstep
      _ ≤ A*Real.sqrt (denseEpsilon g n)*volumeModel P t q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδε) hA.le) hV
      _ ≤ A*Real.sqrt (denseEpsilon g n)*
          ((A*Real.sqrt (denseEpsilon g n))^k*volumeModel P g n) :=
        mul_le_mul_of_nonneg_left hIH (by positivity)
      _ = _ := by rw [pow_succ]; ring

end WP.V5.EndpointPlanar
