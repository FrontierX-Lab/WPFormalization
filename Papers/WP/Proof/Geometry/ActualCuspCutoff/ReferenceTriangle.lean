import Mathlib

/-! Exact area, energy and plateau of the affine interpolation on a
standard equilateral triangle, as used in Appendix N.3 Step 4. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
open Set MeasureTheory Filter
open scoped ENNReal

namespace WP.V5.Spectral.PlanarCutoffs

private abbrev s := Real.sqrt (3:ℝ)
private lemma s_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
private lemma s_square : s^2 = 3 := Real.sq_sqrt (by norm_num)

/-- The equilateral unit triangle in height/horizontal order. -/
def referenceTriangle : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 0 (s/2) ∧ p.2 ∈ Icc (p.1/s) (1-p.1/s)}

theorem referenceTriangle_measurable : MeasurableSet referenceTriangle :=
  (measurable_fst measurableSet_Icc).inter
    ((measurableSet_le (measurable_fst.div_const _) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.sub (measurable_fst.div_const _))))

/-- Literal Lebesgue area of the original reference triangle. -/
theorem reference_triangle_area :
    volume referenceTriangle = ENNReal.ofReal (s/4) := by
  let I := Icc (0:ℝ) (s/2)
  let g (y : ℝ) := 1 - 2*y/s
  have hSection (y : ℝ) :
      volume (Prod.mk y ⁻¹' referenceTriangle) = I.indicator (fun y => ENNReal.ofReal (g y)) y := by
    by_cases hy : y ∈ I
    · have he : Prod.mk y ⁻¹' referenceTriangle = Icc (y/s) (1-y/s) := by
        ext x
        simp only [referenceTriangle,mem_preimage,mem_ofPred_eq,show y ∈ Icc 0 (s/2) from hy,true_and]
      rw [he,Real.volume_Icc,Set.indicator_of_mem hy]
      congr 1
      dsimp only [g]
      ring
    · have he : Prod.mk y ⁻¹' referenceTriangle = ∅ := by
        ext x
        simp only [referenceTriangle,mem_preimage,mem_ofPred_eq,
          show y ∉ Icc 0 (s/2) from hy,false_and,mem_empty_iff_false]
      rw [he,measure_empty,Set.indicator_of_notMem hy]
  have hh : 0 ≤ s/2 := (half_pos s_pos).le
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hgn : 0 ≤ᵐ[volume.restrict I] g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    change 0 ≤ 1-2*y/s
    have hyle : 2*y ≤ s := by linarith only [hy.2]
    exact sub_nonneg.mpr ((div_le_one s_pos).mpr hyle)
  rw [Measure.volume_eq_prod,Measure.prod_apply referenceTriangle_measurable]
  simp_rw [hSection]
  rw [lintegral_indicator measurableSet_Icc,
    ←ofReal_integral_eq_lintegral_ofReal (hg.continuousOn.integrableOn_Icc) hgn]
  congr 1
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hh]
  have hy : IntervalIntegrable (fun y : ℝ => (2/s)*y) volume 0 (s/2) :=
    (show Continuous (fun y : ℝ => (2/s)*y) by fun_prop).intervalIntegrable _ _
  have hg' : (fun y => g y) = fun y => 1-(2/s)*y := by
    funext y
    dsimp only [g]
    ring
  rw [hg',intervalIntegral.integral_sub intervalIntegrable_const hy,intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,integral_id]
  simp only [sub_zero,smul_eq_mul,mul_one]
  field_simp [s_pos.ne']
  nlinarith only [s_square]

/-- The original affine interpolant, taking data `a,b,c` at vertices
`(0,0),(0,1),(sqrt(3)/2,1/2)` in the same physical chart. -/
def affineTriangleCutoff (a b c : ℝ) (p : ℝ × ℝ) : ℝ :=
  a + (b-a)*p.2 + ((2*c-b-a)/s)*p.1

theorem affine_triangle_vertex_values (a b c : ℝ) :
    affineTriangleCutoff a b c (0,0)=a ∧ affineTriangleCutoff a b c (0,1)=b ∧
      affineTriangleCutoff a b c (s/2,1/2)=c := by
  unfold affineTriangleCutoff
  constructor
  · simp
  constructor
  · simp
  · dsimp only
    field_simp [s_pos.ne']
    ring

/-- Affine transport keeps the full unit interval on each triangle. -/
theorem affine_triangle_cutoff_range {a b c : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1)
    (p : ℝ × ℝ) (hp : p ∈ referenceTriangle) :
    affineTriangleCutoff a b c p ∈ Icc (0:ℝ) 1 := by
  let u := 1-p.2-p.1/s
  let v := p.2-p.1/s
  let w := 2*p.1/s
  have hu : 0 ≤ u := by dsimp only [u]; linarith only [hp.2.2]
  have hv : 0 ≤ v := sub_nonneg.mpr hp.2.1
  have hw : 0 ≤ w := div_nonneg (mul_nonneg (by norm_num) hp.1.1) s_pos.le
  have hs : u+v+w = 1 := by dsimp only [u,v,w]; ring
  have he : affineTriangleCutoff a b c p = u*a+v*b+w*c := by
    unfold affineTriangleCutoff
    dsimp only [u,v,w]
    ring
  rw [he]
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg hu ha.1) (mul_nonneg hv hb.1)) (mul_nonneg hw hc.1)
  · calc
      _ ≤ u*1+v*1+w*1 := add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left ha.2 hu) (mul_le_mul_of_nonneg_left hb.2 hv))
        (mul_le_mul_of_nonneg_left hc.2 hw)
      _ = 1 := by simpa only [mul_one] using hs

@[simp] theorem affine_triangle_cutoff_constant (a : ℝ) (p : ℝ × ℝ) :
    affineTriangleCutoff a a a p = a := by unfold affineTriangleCutoff; ring

/-- The two actual directional derivatives of a reference triangle
interpolant, constant on the whole triangle and on its plane. -/
theorem affine_triangle_cutoff_gradient (a b c : ℝ) (p : ℝ × ℝ) :
    (fderiv ℝ (affineTriangleCutoff a b c) p) (1,0) = (2*c-b-a)/s ∧
    (fderiv ℝ (affineTriangleCutoff a b c) p) (0,1) = b-a := by
  let T : (ℝ × ℝ) →L[ℝ] ℝ :=
    ((2*c-b-a)/s) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (b-a) • ContinuousLinearMap.snd ℝ ℝ ℝ
  have h : HasFDerivAt (affineTriangleCutoff a b c) T p := by
    have he : affineTriangleCutoff a b c = fun q => T q + a := by
      funext q
      simp [T,affineTriangleCutoff]
      ring
    rw [he]
    exact T.hasFDerivAt.add_const a
  rw [h.fderiv]
  simp [T]

/-- Exact smooth Dirichlet energy on each reference triangle. The three
physical edge differences appear once each with the correct constant. -/
theorem affine_triangle_cutoff_energy (a b c : ℝ) :
    (∫⁻ p in referenceTriangle, ENNReal.ofReal
      ((fderiv ℝ (affineTriangleCutoff a b c) p (1,0))^2 +
        (fderiv ℝ (affineTriangleCutoff a b c) p (0,1))^2)) =
      ENNReal.ofReal (s/6*((a-b)^2+(b-c)^2+(c-a)^2)) := by
  simp_rw [(affine_triangle_cutoff_gradient a b c _).1,(affine_triangle_cutoff_gradient a b c _).2]
  rw [setLIntegral_const,reference_triangle_area,←ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [s_pos.ne']
  rw [s_square]
  ring

end WP.V5.Spectral.PlanarCutoffs
