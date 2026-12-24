import Papers.WP.Proof.RandomGeometry.V5Dense.DenseEndpointVariance
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.GenusWindow

noncomputable section
set_option autoImplicit false
namespace WP.V5.EndpointPlanar
open Set Filter WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseShifts
open scoped Topology

/-- Finite uniform bounds for the exact endpoint deficit in the high-density
range. The constants precede both genus and cusp count. -/
theorem dense_epsilon_uniform :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ g n : ℕ, 2 ≤ g → K*(g:ℝ) ≤ n →
      2 ≤ n ∧ primitiveSaddleX g n ∈ Ioo (0:ℝ) xCritical ∧
      0 < denseEpsilon g n ∧ denseEpsilon g n ≤ 1 ∧
      (g:ℝ) ≤ denseEpsilon g n*(n:ℝ) ∧
      denseEpsilon g n*(n:ℝ) ≤ 8*(g:ℝ) := by
  have he : ∀ᶠ x in 𝓝[<] xCritical,
      1 ≤ (1-x/xCritical)*Psi x ∧ (1-x/xCritical)*Psi x ≤ 2 := by
    filter_upwards [epsilon_mean_critical.eventually_const_lt (by norm_num : (1:ℝ)<5/4),
      epsilon_mean_critical.eventually_lt_const (by norm_num : (5/4:ℝ)<2)] with x ha hb
    exact ⟨ha.le,hb.le⟩
  obtain ⟨δ,hδ,hnear⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  let x₀ : ℝ := max (xCritical/2) (xCritical-δ/2)
  have hx0 : 0 < x₀ := (half_pos xCritical_pos_parameter).trans_le (le_max_left _ _)
  have hx0c : x₀ < xCritical := max_lt_iff.mpr ⟨half_lt_self xCritical_pos_parameter, by linarith⟩
  obtain ⟨K,hK,habove⟩ := GenusBridge.saddle_above x₀ hx0 hx0c
  refine ⟨max 2 K,le_max_left _ _,?_⟩
  intro g n hg hng
  obtain ⟨hn,hx⟩ := habove g n hg
    ((mul_le_mul_of_nonneg_right (le_max_right 2 K) (Nat.cast_nonneg g)).trans hng)
  let x := primitiveSaddleX g n
  have hxPos : 0 < x := hx0.trans hx.1
  have hnearx : dist x xCritical < δ := by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
    have hb : xCritical-δ/2 ≤ x₀ := le_max_right _ _
    linarith [hx.1]
  have hlim := hnear hnearx hx.2
  have hε : 0 < denseEpsilon g n := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx.2)
  have hε1 : denseEpsilon g n ≤ 1 := by
    unfold denseEpsilon
    linarith [div_nonneg hxPos.le xCritical_pos_parameter.le]
  have hcenter := exact_saddle_center g n (by omega) hn
  rw [primitive_complexity g (by omega),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at hcenter
  have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hh : 0 ≤ 2*(g:ℝ)-1 := by linarith
  have hscale : (2*(g:ℝ)-1)*((1-x/xCritical)*Psi x) = denseEpsilon g n*((n:ℝ)-1) := by
    rw [hcenter]
    unfold denseEpsilon x
    ring
  have hlo := mul_le_mul_of_nonneg_left hlim.1 hh
  have hhi := mul_le_mul_of_nonneg_left hlim.2 hh
  rw [hscale] at hlo hhi
  refine ⟨hn,⟨hxPos,hx.2⟩,hε,hε1,?_,?_⟩
  · calc
      _ ≤ (2*(g:ℝ)-1)*1 := by linarith
      _ ≤ denseEpsilon g n*((n:ℝ)-1) := hlo
      _ ≤ denseEpsilon g n*(n:ℝ) := mul_le_mul_of_nonneg_left (by linarith) hε.le
  · calc
      _ ≤ denseEpsilon g n*(2*((n:ℝ)-1)) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ = 2*(denseEpsilon g n*((n:ℝ)-1)) := by ring
      _ ≤ 2*((2*(g:ℝ)-1)*2) := mul_le_mul_of_nonneg_left hhi (by norm_num)
      _ ≤ _ := by linarith

/-- Planar genus exchanges keep the exact residual saddle a comparable
distance from the critical radius. The assertion is simultaneous over the
whole half-genus exchange range. -/
theorem planar_saddle_deficit_uniform :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ g n k : ℕ, 4 ≤ g → K*(g:ℝ) ≤ n → 2*k ≤ g →
      let G := g-k
      let N := n+2*k
      primitiveSaddleX G N ∈ Ioo (0:ℝ) xCritical ∧
      denseEpsilon g n/32 ≤ denseEpsilon G N ∧
      denseEpsilon G N ≤ 8*denseEpsilon g n := by
  obtain ⟨K,hK,hscale⟩ := dense_epsilon_uniform
  refine ⟨K,hK,?_⟩
  intro g n k hg hn hk
  dsimp only
  let G := g-k
  let N := n+2*k
  have hG : 2 ≤ G := by dsimp [G]; omega
  have hGg : G ≤ g := Nat.sub_le _ _
  have hNg : n ≤ N := by dsimp [N]; omega
  have hKg : K*(G:ℝ) ≤ N :=
    ((mul_le_mul_of_nonneg_left (by exact_mod_cast hGg) (by linarith : 0 ≤ K)).trans hn).trans
      (by exact_mod_cast hNg)
  obtain ⟨hn2,hx,hε,_,hlo,hhi⟩ := hscale g n (by omega) hn
  obtain ⟨hN2,hxG,hεG,_,hloG,hhiG⟩ := hscale G N hG hKg
  have hgn : g ≤ n := by
    have hR : (g:ℝ) ≤ n := (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith : 1 ≤ K)).trans hn
    exact_mod_cast hR
  have hnN : (N:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show N ≤ 2*n by dsimp [N]; omega)
  have hgG : (g:ℝ) ≤ 2*(G:ℝ) := by exact_mod_cast (show g ≤ 2*G by dsimp [G]; omega)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨hxG,?_ ,?_⟩
  · apply (mul_le_mul_iff_left₀ (show 0 < (n:ℝ) by exact hnR)).mp
    have hchain : denseEpsilon g n*(n:ℝ) ≤ 32*(denseEpsilon G N*(n:ℝ)) := by
      calc
        _ ≤ 8*(g:ℝ) := hhi
        _ ≤ 16*(G:ℝ) := by linarith
        _ ≤ 16*(denseEpsilon G N*(N:ℝ)) := mul_le_mul_of_nonneg_left hloG (by norm_num)
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hnN hεG.le]
    nlinarith only [hchain]
  · apply (mul_le_mul_iff_left₀ hnR).mp
    have hNgR : (n:ℝ) ≤ N := by exact_mod_cast hNg
    have hGgR : (G:ℝ) ≤ g := by exact_mod_cast hGg
    calc
      denseEpsilon G N*(n:ℝ) ≤ denseEpsilon G N*(N:ℝ) :=
        mul_le_mul_of_nonneg_left hNgR hεG.le
      _ ≤ 8*(G:ℝ) := hhiG
      _ ≤ 8*(g:ℝ) := mul_le_mul_of_nonneg_left hGgR (by norm_num)
      _ ≤ (8*denseEpsilon g n)*(n:ℝ) := by nlinarith only [hlo]

end WP.V5.EndpointPlanar
