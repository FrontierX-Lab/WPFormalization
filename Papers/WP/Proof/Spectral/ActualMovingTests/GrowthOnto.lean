import Papers.WP.Proof.Spectral.ActualMovingTests.PositiveCoordinate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace WP.V5.Spectral.ActualMovingTests
open Set Filter MeasureTheory
open WP.V5.Task2.CriticalMoving
open scoped Topology

/-- Coercive linear growth of the SAME literal F onIci0. At0 only its
proved continuity is used; derivatives are required only on interiorIci0. -/
lemma coordinate_linear_growth (b : HuangMultiplier) {t : ℝ} (ht : 0≤t) :
    1+((∫ u, b.h u*u^2)/2)*t ≤ coordinate b t := by
  have hd : DifferentiableOn ℝ (coordinate b) (interior (Ici (0:ℝ))) := by
    intro s hs
    have hs' : 0<s := by simpa only [interior_Ici,mem_Ioi] using hs
    exact (coordinate_hasDerivAt_pos b hs').differentiableAt.differentiableWithinAt
  have hl : ∀ s ∈ interior (Ici (0:ℝ)),
      (∫ u, b.h u*u^2)/2 ≤ deriv (coordinate b) s := by
    intro s hs
    exact (coordinate_derivative_lower_bound b (by simpa only [interior_Ici,mem_Ioi] using hs)).1
  have hh := (convex_Ici (0:ℝ)).mul_sub_le_image_sub_of_le_deriv
    (coordinate_continuous b).continuousOn hd hl (0:ℝ) (by norm_num) t ht ht
  simp only [sub_zero,coordinate_zero] at hh
  linarith

/-- Every x>=1 has an actual nonnegative preimage under the SAME F.
The finite IVT interval is explicitly bounded using its actual second moment. -/
lemma coordinate_bijOn_nonneg (b : HuangMultiplier) :
    BijOn (coordinate b) (Ici 0) (Ici 1) := by
  refine ⟨?_,(coordinate_strictMonoOn b).injOn,?_⟩
  · intro t ht
    have h0 : (0:ℝ) ∈ Ici (0:ℝ) := by norm_num
    simpa only [coordinate_zero,mem_Ici] using
      (coordinate_strictMonoOn b).monotoneOn h0 ht ht
  · intro x hx
    let κ : ℝ := (∫ u, b.h u*u^2)/2
    have hκ : 0<κ := half_pos (second_moment_pos b)
    let T : ℝ := (x-1)/κ
    have hT : 0≤T := div_nonneg (sub_nonneg.mpr hx) hκ.le
    have hEq : κ*T=x-1 := by dsimp only [T];field_simp
    have hupper : x≤coordinate b T := by
      have hh := coordinate_linear_growth b hT
      change 1+κ*T≤coordinate b T at hh
      rw [hEq] at hh
      linarith
    have hsur := (coordinate_continuous b).continuousOn.surjOn_Icc
      (s := Icc (0:ℝ) T) (a := 0) (b := T)
      (by exact ⟨le_rfl,hT⟩) (by exact ⟨hT,le_rfl⟩)
    have hmem : x ∈ Icc (coordinate b 0) (coordinate b T) :=
      ⟨by simpa only [coordinate_zero,mem_Ici] using hx,hupper⟩
    obtain ⟨t,ht,hval⟩ := hsur hmem
    exact ⟨t,ht.1,hval⟩

#print axioms coordinate_linear_growth
#print axioms coordinate_bijOn_nonneg
end WP.V5.Spectral.ActualMovingTests
