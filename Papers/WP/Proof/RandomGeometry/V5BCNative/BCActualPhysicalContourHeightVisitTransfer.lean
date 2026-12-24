import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourHeight
import Mathlib.Topology.UniformSpace.HeineCantor

/-! The true physical height is affine on every directed visit. Its endpoint
grid controls the whole normalized path, including a changing comparison clock. -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology
open scoped unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry

private theorem physicalVisitLength_pos (t : FiniteTree) :
    0 < (finiteContourEdgeVisits t).length := by
  rw [finiteContourEdgeVisits_length]
  have h := t.1.numLeaves_pos
  omega

/-- The end of a genuine directed traversal, in the actual normalized clock. -/
def physicalVisitEndTime (t : FiniteTree) (i : Fin (finiteContourEdgeVisits t).length) : I :=
  ⟨((i.val : ℝ) + 1) / (finiteContourEdgeVisits t).length, by
    have hL : 0 < ((finiteContourEdgeVisits t).length : ℝ) :=
      Nat.cast_pos.mpr (physicalVisitLength_pos t)
    refine ⟨by positivity, (div_le_one hL).mpr ?_⟩
    exact_mod_cast Nat.succ_le_of_lt i.isLt⟩

/-- Every actual contour time lies on one directed visit. Its distance in time
and in normalized height from the end of that visit are bounded by one step. -/
theorem finiteNormalizedContourHeight_near_physicalVisitEnd (t : FiniteTree) (s : I) :
    ∃ i : Fin (finiteContourEdgeVisits t).length,
      dist s (physicalVisitEndTime t i) ≤ ((finiteContourEdgeVisits t).length : ℝ)⁻¹ ∧
      dist (finiteNormalizedContourHeight t s)
        (finiteNormalizedContourHeight t (physicalVisitEndTime t i)) ≤
          (Real.sqrt ((t.1.numLeaves : ℝ) + 1))⁻¹ := by
  let T := decode t.1 t.2
  let L := (finiteContourEdgeVisits t).length
  let x := (L : ℝ) * (s : ℝ)
  let c := (Real.sqrt ((t.1.numLeaves : ℝ) + 1))⁻¹
  have hLNat : 0 < L := physicalVisitLength_pos t
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr hLNat
  have hx0 : 0 ≤ x := mul_nonneg hL.le s.property.1
  have hx1 : x ≤ L := by
    simpa only [x, mul_one] using mul_le_mul_of_nonneg_left s.property.2 hL.le
  have hstep : ∃ (i : Fin L) (θ : ℝ), θ ∈ Icc (0 : ℝ) 1 ∧ x = (i.val : ℝ) + θ := by
    rcases lt_or_eq_of_le hx1 with h | h
    · let k := Nat.floor x
      have hLow : (k : ℝ) ≤ x := Nat.floor_le hx0
      have hHigh : x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      have hIndex : k < L := Nat.cast_lt.mp (hLow.trans_lt h)
      exact ⟨⟨k, hIndex⟩, x - (k : ℝ),
        ⟨sub_nonneg.mpr hLow, by linarith⟩, by simp⟩
    · have hIndex : L - 1 < L := by omega
      refine ⟨⟨L - 1, hIndex⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [h, Nat.cast_sub (by omega)]
      ring
  obtain ⟨i, θ, hθ, hTime⟩ := hstep
  have hEndTime : (L : ℝ) * (physicalVisitEndTime t i : ℝ) = (i.val : ℝ) + 1 := by
    change (L : ℝ) * (((i.val : ℝ) + 1) / (L : ℝ)) = _
    field_simp
  refine ⟨i, ?_, ?_⟩
  · change |(s : ℝ) - (physicalVisitEndTime t i : ℝ)| ≤ (L : ℝ)⁻¹
    apply (mul_le_mul_iff_right₀ hL).mp
    have hMul : (L : ℝ) * |(s : ℝ) - (physicalVisitEndTime t i : ℝ)| =
        |x - ((i.val : ℝ) + 1)| := by
      calc
        _ = |(L : ℝ) * ((s : ℝ) - (physicalVisitEndTime t i : ℝ))| := by
          rw [abs_mul, abs_of_pos hL]
        _ = _ := by rw [mul_sub, hEndTime]
    rw [mul_inv_cancel₀ hL.ne', hMul, hTime]
    exact abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · change |c * contourHeightAt T x -
        c * contourHeightAt T ((L : ℝ) * (physicalVisitEndTime t i : ℝ))| ≤ c
    rw [hTime, hEndTime, contourHeightAt_step T i hθ,
      contourHeightAt_step T i ⟨show (0 : ℝ) ≤ 1 by norm_num, le_rfl⟩]
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c)]
    suffices h : |(if ((contourEdgeVisits T).get i).2 then θ else 1 - θ) -
        (if ((contourEdgeVisits T).get i).2 then 1 else 1 - 1)| ≤ 1 by
      rw [show (((contourEdgeVisits T).get i).1.length : ℝ) +
          (if ((contourEdgeVisits T).get i).2 then θ else 1 - θ) -
          ((((contourEdgeVisits T).get i).1.length : ℝ) +
          (if ((contourEdgeVisits T).get i).2 then 1 else 1 - 1)) =
          (if ((contourEdgeVisits T).get i).2 then θ else 1 - θ) -
          (if ((contourEdgeVisits T).get i).2 then 1 else 1 - 1) by ring]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ c)
    cases ((contourEdgeVisits T).get i).2 <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, sub_self, sub_zero] <;>
      exact abs_le.mpr ⟨by linarith [hθ.1, hθ.2], by linarith [hθ.1, hθ.2]⟩

/-- Extend convergence at all actual directed visit endpoints to the full
continuously interpolated normalized height, allowing a comparison clock.
The endpoint and clock errors are taken uniformly in the original contour ranks. -/
theorem finiteNormalizedContourHeight_tendsto_of_physicalVisitEnd
    (t : ℕ → FiniteTree) (A : ℕ → C(I, ℝ)) (H : C(I, ℝ))
    (u : ∀ n, Fin (finiteContourEdgeVisits (t n)).length → I)
    (hA : Tendsto A atTop (𝓝 H)) (hSize : Tendsto (fun n => (t n).1.numLeaves) atTop atTop)
    (hEnd : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i,
      dist (finiteNormalizedContourHeight (t n) (physicalVisitEndTime (t n) i)) (A n (u n i)) ≤ ε)
    (hClock : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ i,
      dist (physicalVisitEndTime (t n) i) (u n i) ≤ ε) :
    Tendsto (fun n => finiteNormalizedContourHeight (t n)) atTop (𝓝 H) := by
  have hL : Tendsto (fun n => ((finiteContourEdgeVisits (t n)).length : ℝ)) atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop.comp hSize)
    apply Eventually.of_forall
    intro n
    change ((t n).1.numLeaves : ℝ) ≤ ((finiteContourEdgeVisits (t n)).length : ℝ)
    exact_mod_cast (show (t n).1.numLeaves ≤ (finiteContourEdgeVisits (t n)).length by
      rw [finiteContourEdgeVisits_length]
      have h := (t n).1.numLeaves_pos
      omega)
  have hMesh := tendsto_inv_atTop_zero.comp hL
  have hStep : Tendsto (fun n => (Real.sqrt (((t n).1.numLeaves : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.comp hSize)))
  rw [Metric.tendsto_nhds] at hA ⊢
  intro ε hε
  have hUC : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous H.continuous
  obtain ⟨δ, hδ, hH⟩ := Metric.uniformContinuous_iff.mp hUC (ε / 5) (by positivity)
  filter_upwards [hA (ε / 5) (by positivity), hEnd (ε / 5) (by positivity),
    hClock (δ / 3) (by positivity), (tendsto_order.mp hMesh).2 (δ / 3) (by positivity),
    (tendsto_order.mp hStep).2 (ε / 5) (by positivity)] with n hnA hnEnd hnClock hnMesh hnStep
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0 ≤ 4 * ε / 5)).mpr ?_)
    (by linarith)
  intro s
  obtain ⟨i, hsClock, hsHeight⟩ := finiteNormalizedContourHeight_near_physicalVisitEnd (t n) s
  have hs : dist (u n i) s < δ := by
    have hsplit := dist_triangle (u n i) (physicalVisitEndTime (t n) i) s
    rw [dist_comm (u n i) (physicalVisitEndTime (t n) i),
      dist_comm (physicalVisitEndTime (t n) i) s] at hsplit
    change ((finiteContourEdgeVisits (t n)).length : ℝ)⁻¹ < δ / 3 at hnMesh
    linarith [hnClock i]
  have hPoint : dist (A n (u n i)) (H (u n i)) ≤ ε / 5 :=
    ((ContinuousMap.dist_le (by positivity : 0 ≤ ε / 5)).mp hnA.le) _
  have h₁ := dist_triangle (finiteNormalizedContourHeight (t n) s)
    (finiteNormalizedContourHeight (t n) (physicalVisitEndTime (t n) i)) (H s)
  have h₂ := dist_triangle (finiteNormalizedContourHeight (t n) (physicalVisitEndTime (t n) i))
    (A n (u n i)) (H s)
  have h₃ := dist_triangle (A n (u n i)) (H (u n i)) (H s)
  linarith [hnEnd i, hH hs]

end WP.V5.Brownian.BC
