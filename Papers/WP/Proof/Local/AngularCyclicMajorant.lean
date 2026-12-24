import Papers.WP.Proof.Local.AngularCyclicSector

/-! Symmetric domination and pointwise cancellation on the open simplex. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis WP.V5.Brownian.BC.CoefficientRoot WP.V5.Brownian.AnalyticClosure

private theorem cyclic_permutation (e x y z : ℝ) :
    cyclicCotangent e x y z = cyclicCotangent e y z x := by
  unfold cyclicCotangent
  ring

private theorem weighted_largest {C e x y z : ℝ} (hC : 0 < C)
    (hH : ∀ t ∈ Ioo (0 : ℝ) Real.pi, |H t| ≤ C * (Real.pi - t))
    (he : 0 < e) (hx : 0 < x) (hy : 0 < y) (hxz : x ≤ z) (hyz : y ≤ z)
    (hs : x + y + z = Real.pi) :
    |H x * H y * H z * cyclicCotangent e x y z| ≤ cornerCost C / (Real.pi-z) := by
  rcases le_total x y with ht | ht
  · exact weighted_sector hC hH he hx ht hyz hs
  · have h : cyclicCotangent e x y z = cyclicCotangent e y x z := by
      unfold cyclicCotangent
      ring
    rw [h,mul_comm (H x)]
    exact weighted_sector hC hH he hy ht hxz (by linarith)

def angleMajorant (B x y : ℝ) := B / (Real.pi-x) + B / (Real.pi-y) + B / (x+y)

theorem weightedCyclic_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ e : ℝ, 0 < e → ∀ x y : ℝ, 0 < x → 0 < y →
      x + y < Real.pi → |weightedCyclic e x y| ≤ angleMajorant B x y := by
  obtain ⟨c,C,hc,hC,h⟩ := actual_H_linear_boundary_bounds_closed
  have hH (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) Real.pi) : |H t| ≤ C * (Real.pi-t) := by
    have hw := h t ⟨ht.1.le,ht.2.le⟩
    rw [abs_of_nonneg ((mul_nonneg hc.le (sub_nonneg.mpr ht.2.le)).trans hw.1)]
    exact hw.2
  have hB : 0 < cornerCost C := by unfold cornerCost; positivity
  refine ⟨_,hB,fun e he x y hx hy ht => ?_⟩
  let z := Real.pi-x-y
  have hz : 0 < z := by unfold z; linarith
  have hs : x+y+z = Real.pi := by unfold z; ring
  have h₁ : 0 ≤ cornerCost C / (Real.pi-x) := div_nonneg hB.le (by linarith)
  have h₂ : 0 ≤ cornerCost C / (Real.pi-y) := div_nonneg hB.le (by linarith)
  have h₃ : 0 ≤ cornerCost C / (x+y) := by positivity
  change |H x * H y * H z * cyclicCotangent e x y z| ≤ _
  unfold angleMajorant
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · have hh := weighted_largest hC hH he hx hy (hxy.trans hyz) hyz hs
      rw [show Real.pi-z = x+y by linarith] at hh
      linarith
    · rw [cyclic_permutation,cyclic_permutation e y,mul_comm (H x * H y),← mul_assoc]
      have hh := weighted_largest hC hH he hz hx hzy hxy (by linarith)
      linarith
  · rcases le_total x z with hxz | hzx
    · have hh := weighted_largest hC hH he hx hy hxz (hyx.trans hxz) hs
      rw [show Real.pi-z = x+y by linarith] at hh
      linarith
    · rw [cyclic_permutation,mul_assoc (H x),mul_comm (H x)]
      have hh := weighted_largest hC hH he hy hz hyx hzx (by linarith)
      linarith

theorem weightedCyclic_limit {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x + y < Real.pi) :
    Tendsto (fun e => weightedCyclic e x y) (𝓝[>] 0) (𝓝 (angularTripleWeight x y)) := by
  have hc (a : ℝ) (ha : 0 < a) (ha' : a < Real.pi) :
      Tendsto (fun e => actualRegularizedCotangent e a) (𝓝[>] 0) (𝓝 (Real.cot a)) := by
    have ht : Tendsto (fun e : ℝ => Real.sin a ^ 2 / (Real.sin a ^ 2 + e)) (𝓝[>] 0) (𝓝 1) := by
      have hp := pow_ne_zero 2 (Real.sin_pos_of_pos_of_lt_pi ha ha').ne'
      have hu : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have he := (tendsto_const_nhds (x := Real.sin a ^ 2)).div
        (hu.const_add (Real.sin a ^ 2)) (by simpa using hp)
      rw [add_zero, div_self hp] at he
      exact he
    simp_rw [actualRegularizedCotangent_eq_mul]
    simpa using ht.mul_const (Real.cot a)
  have ha := hc x hx (by linarith)
  have hb := hc y hy (by linarith)
  have hd := hc (Real.pi-x-y) (by linarith) (by linarith)
  have hm := (((ha.mul hb).add (hb.mul hd)).add (hd.mul ha)).const_mul (angularTripleWeight x y)
  rw [angularSimplex_cotangent_identity x y hx hy h,mul_one] at hm
  exact hm

end WP.V5.Brownian.StationaryAnalytic
