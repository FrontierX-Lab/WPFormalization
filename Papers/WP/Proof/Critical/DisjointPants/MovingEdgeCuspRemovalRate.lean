import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeCampbellNormalization
import Papers.WP.Proof.V5.ShortCurves.Proofs.ZeroDensity.Core
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The quantitative finite WP factor in the original moving Campbell
integral, uniform up to √g cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Critical.DisjointPants

open WP WP.External WP.V5.Stage1.ShortZeroDensity
open Filter Real
open scoped _root_.Topology

universe u v

private theorem inverse_ratio_error {x e : ℝ} (he : 0≤e) (hE : e≤1/2) (hx : |x-1|≤e) :
    |x⁻¹-1|≤2*e ∧ |x⁻¹|≤2 := by
  have hhalf : 1/2≤x := by linarith only [(abs_le.mp hx).1,hE]
  have hx₀ : 0<x := (by norm_num : (0:ℝ)<1/2).trans_le hhalf
  have hEq : x⁻¹-1=-(x-1)/x := by field_simp; ring
  have hInv : |x⁻¹|≤2 := by
    rw [abs_of_nonneg (inv_nonneg.mpr hx₀.le)]
    rw [←one_div]
    exact (div_le_iff₀ hx₀).mpr (by linarith only [hhalf])
  refine ⟨?_,hInv⟩
  rw [hEq,abs_div,abs_neg,abs_of_nonneg hx₀.le]
  calc
    _ ≤ e/x := div_le_div_of_nonneg_right hx hx₀.le
    _ ≤ e/(1/2) := div_le_div_of_nonneg_left he (by norm_num) hhalf
    _ = 2*e := by ring

/-- Quantitative fixed cusp removal on the original WP volumes for every fixed
number of actual removed slots, uniformly in all n≤√g. -/
theorem moving_edge_wp_cusp_removal_error {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    (r : ℕ) :
    ∃ A : ℝ, 0<A ∧ ∃ g₀ : ℕ, ∀ g≥g₀, ∀ n≥r, (n:ℝ)≤ sqrt (g:ℝ) →
      |(8*Real.pi^2*g)^r * cuspVolume G g (n-r)/cuspVolume G g n-1| ≤ A/sqrt (g:ℝ) := by
  obtain ⟨C,hC,G₀,hRatio⟩ := numerical_uniform_cusp_error P
  let C₁ := 3*C+2
  have hC₁ : 0<C₁ := by dsimp only [C₁]; positivity
  have hSmall : Tendsto (fun g : ℕ => C₁/sqrt (g:ℝ)) atTop (𝓝 0) := by
    have hG : Tendsto (fun g : ℕ => (g:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hG)).const_mul C₁
  obtain ⟨G₁,hG₁⟩ := eventually_atTop.mp (hSmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)))
  let g₀ := max 2 (max G₀ G₁)
  have hAll : ∀ r : ℕ, ∃ A : ℝ, 0<A ∧ ∀ g≥g₀, ∀ n≥r, (n:ℝ)≤ sqrt (g:ℝ) →
      |(8*Real.pi^2*g)^r * volumeModel P g (n-r)/volumeModel P g n-1| ≤ A/sqrt (g:ℝ) := by
    intro r
    induction r with
    | zero =>
      refine ⟨1,one_pos,?_⟩
      intro g hg n _ _
      have hg₂ : 2≤g := (le_max_left _ _).trans hg
      rw [Nat.sub_zero,pow_zero,one_mul,div_self (volume_pos P g n hg₂).ne',sub_self,abs_zero]
      positivity
    | succ r ih =>
      obtain ⟨A,hA,hIH⟩ := ih
      refine ⟨2*A+2*C₁,by positivity,?_⟩
      intro g hg n hn hN
      let α : ℝ := 8*Real.pi^2*g
      let j := n-(r+1)
      let X := α^r * volumeModel P g (n-r)/volumeModel P g n
      let q := volumeModel P g (j+1)/(α*volumeModel P g j)
      let e := C₁/sqrt (g:ℝ)
      have hg₂ : 2≤g := (le_max_left _ _).trans hg
      have hg₁ : 1≤(g:ℝ) := by exact_mod_cast (show 1≤g by omega)
      have hg₀ : 0<(g:ℝ) := zero_lt_one.trans_le hg₁
      have hS₀ : 0<sqrt (g:ℝ) := sqrt_pos.mpr hg₀
      have hSle : sqrt (g:ℝ)≤(g:ℝ) := (sqrt_le_iff.mpr ⟨hg₀.le,by nlinarith [mul_nonneg hg₀.le (sub_nonneg.mpr hg₁)]⟩)
      have hNg : (n:ℝ)/g≤1 := (div_le_iff₀ hg₀).mpr (by simpa only [one_mul] using hN.trans hSle)
      have h0 : G₀≤g := ((le_max_left _ _).trans (le_max_right 2 _)).trans hg
      have h1 : G₁≤g := ((le_max_right _ _).trans (le_max_right 2 _)).trans hg
      have hq₀ : |q-1|≤3*C/g+2*((n:ℝ)/g) := hRatio g h0 n hNg j (Nat.sub_le _ _)
      have hN' : (n:ℝ)/g≤1/sqrt (g:ℝ) := by
        calc
          _ ≤ sqrt (g:ℝ)/g := div_le_div_of_nonneg_right hN hg₀.le
          _ = sqrt (g:ℝ)/(sqrt (g:ℝ))^2 := by rw [sq_sqrt hg₀.le]
          _ = _ := by field_simp [hS₀.ne']
      have hq : |q-1|≤e := by
        calc
          _ ≤ 3*C/g+2*((n:ℝ)/g) := hq₀
          _ ≤ 3*C/sqrt (g:ℝ)+2*(1/sqrt (g:ℝ)) :=
            add_le_add (div_le_div_of_nonneg_left (by positivity) hS₀ hSle)
              (mul_le_mul_of_nonneg_left hN' (by norm_num))
          _ = e := by dsimp only [e,C₁]; ring
      have he : 0≤e := div_nonneg hC₁.le hS₀.le
      obtain ⟨hqD,hqAbs⟩ := inverse_ratio_error he (hG₁ g h1).le hq
      have hj : j+1=n-r := by dsimp only [j]; omega
      have hX : |X-1|≤A/sqrt (g:ℝ) := hIH g hg n (by omega) hN
      have hEq : α^(r+1)*volumeModel P g j/volumeModel P g n=X*q⁻¹ := by
        dsimp only [X,q]
        rw [hj,pow_succ,inv_div]
        field_simp [(volume_pos P g (n-r) hg₂).ne']
      change |α^(r+1)*volumeModel P g j/volumeModel P g n-1|≤(2*A+2*C₁)/sqrt (g:ℝ)
      rw [hEq,show X*q⁻¹-1=(X-1)*q⁻¹+(q⁻¹-1) by ring]
      calc
        _ ≤ |(X-1)*q⁻¹|+|q⁻¹-1| := abs_add_le _ _
        _ ≤ (A/sqrt (g:ℝ))*2+2*e := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul hX hqAbs (abs_nonneg _) (by positivity)) hqD
        _ = _ := by dsimp only [e]; ring
  obtain ⟨A,hA,hAll⟩ := hAll r
  refine ⟨A,hA,g₀,?_⟩
  intro g hg n hn hN
  have hg₂ : 2≤g := (le_max_left _ _).trans hg
  have hs (k : ℕ) : Stable g k := by unfold Stable; omega
  rw [Geometry.cuspVolume_eq_volumeModel P G _ _ (hs _),
    Geometry.cuspVolume_eq_volumeModel P G _ _ (hs _)]
  exact hAll g hg n hn hN

end WP.V5.Critical.DisjointPants
