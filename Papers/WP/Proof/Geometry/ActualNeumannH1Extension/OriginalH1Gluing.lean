import Papers.WP.Proof.Geometry.ActualNeumannH1Extension.OriginalH1EnergyExtension
import Papers.WP.Proof.Geometry.ActualWeakGradient.C1WeakGradient

/-! Genuine matching-trace gluing to the SAME original outer function.
The whole collar has actual weak derivatives and finite L2 mass; its physical
energy is at most three times the original outer-strip energy (two inward,
one unchanged outward). No Neumann/star conclusion is assumed. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem cylinderPeriodic_differentials (v : Plane → ℂ) (hv : cylinderPeriodic v) :
    cylinderPeriodic (cylinderDX v) ∧ cylinderPeriodic (cylinderDY v) := by
  have hfun : (fun p : Plane => v (p + (0, 1))) = v := by
    funext p
    rcases p with ⟨r, theta⟩
    simpa only [Prod.mk_add_mk, add_zero] using hv r theta
  have hd (p : Plane) : fderiv ℝ v (p + (0, 1)) = fderiv ℝ v p := by
    rw [← fderiv_comp_add_right (0, 1), hfun]
  constructor <;> intro r theta
  · simpa only [Prod.mk_add_mk, add_zero, cylinderDX] using
      congrArg (fun A : Plane →L[ℝ] ℂ => A (1, 0)) (hd (r, theta))
  · simpa only [Prod.mk_add_mk, add_zero, cylinderDY] using
      congrArg (fun A : Plane →L[ℝ] ℂ => A (0, 1)) (hd (r, theta))

private theorem continuous_memLp_trace (f : ℝ → ℂ) (hf : Continuous f) :
    MemLp f 2 circleMeasure := by
  unfold circleMeasure
  rw [← restrict_Ioc_eq_restrict_Icc]
  exact (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    ((hf.norm.pow 2).intervalIntegrable 0 1).1

theorem C1_periodic_hasCylinderH1Traces (lo hi : ℝ) (v : Plane → ℂ)
    (hv : ContDiff ℝ 1 v) (hp : cylinderPeriodic v) :
    hasCylinderH1Traces lo hi v (cylinderDX v) (cylinderDY v)
      (fun theta => v (lo, theta)) (fun theta => v (hi, theta)) := by
  have hx : Continuous (cylinderDX v) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hy : Continuous (cylinderDY v) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgrad : WeakGradientOn (openCylinder lo hi) v (cylinderDX v) (cylinderDY v) :=
    weakGradientOn_of_C1
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)) v hv.contDiffOn
  obtain ⟨hpx, hpy⟩ := cylinderPeriodic_differentials v hp
  refine ⟨hgrad, hp, hpx, hpy,
    continuous_memLp_modeCell lo hi v hv.continuous,
    continuous_memLp_modeCell lo hi _ hx, continuous_memLp_modeCell lo hi _ hy,
    continuous_memLp_trace _ (hv.continuous.comp (continuous_const.prodMk continuous_id)),
    continuous_memLp_trace _ (hv.continuous.comp (continuous_const.prodMk continuous_id)),
    (fun _ : ℕ => v), (fun _ => ⟨hv, hp⟩), ?_, ?_, ?_⟩
  · simp only [cylinderH1Converges, cylinderH1Distance, sub_self, eLpNorm_zero, zero_add]
    exact tendsto_const_nhds
  · simp only [cylinderTraceConverges, sub_self]
    change Tendsto (fun _ : ℕ => eLpNorm (0 : ℝ → ℂ) 2 circleMeasure) atTop (𝓝 0)
    simp only [eLpNorm_zero]
    exact tendsto_const_nhds
  · simp only [cylinderTraceConverges, sub_self]
    change Tendsto (fun _ : ℕ => eLpNorm (0 : ℝ → ℂ) 2 circleMeasure) atTop (𝓝 0)
    simp only [eLpNorm_zero]
    exact tendsto_const_nhds

theorem modeCellMeasure_split (lo c hi : ℝ) (hlc : lo ≤ c) (hch : c ≤ hi) :
    modeCellMeasure lo hi = modeCellMeasure lo c + modeCellMeasure c hi := by
  unfold modeCellMeasure
  simp_rw [Measure.volume_eq_prod, ← Measure.prod_restrict, restrict_Ioo_eq_restrict_Ioc]
  rw [← Measure.add_prod, ← Measure.restrict_union
    (Ioc_disjoint_Ioc_of_le (le_refl c)) measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc hlc hch]

theorem cylinderGlue_ae_left (lo c : ℝ) (f g : Plane → ℂ) :
    cylinderGlue c f g =ᵐ[modeCellMeasure lo c] f := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
  simp only [cylinderGlue, ite_eq_left (le_of_lt hp.1.2)]

theorem cylinderGlue_ae_right (c hi : ℝ) (f g : Plane → ℂ) :
    cylinderGlue c f g =ᵐ[modeCellMeasure c hi] g := by
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Icc)] with p hp
  simp only [cylinderGlue, ite_eq_right (not_le.mpr hp.1.1)]

theorem cylinderGlue_memLp (lo c hi : ℝ) (hlc : lo ≤ c) (hch : c ≤ hi)
    (f g : Plane → ℂ) (hf : MemLp f 2 (modeCellMeasure lo c))
    (hg : MemLp g 2 (modeCellMeasure c hi)) :
    MemLp (cylinderGlue c f g) 2 (modeCellMeasure lo hi) := by
  have hL := (memLp_congr_ae (cylinderGlue_ae_left lo c f g)).mpr hf
  have hR := (memLp_congr_ae (cylinderGlue_ae_right c hi f g)).mpr hg
  rw [modeCellMeasure_split lo c hi hlc hch]
  have hmeas := hL.aestronglyMeasurable.add_measure hR.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  exact ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL).add_measure
    ((memLp_two_iff_integrable_sq_norm hR.aestronglyMeasurable).mp hR)

/-- The actual inward H1 extension glued to the unchanged original outer
function, with its full weak gradient on the whole open cylinder. -/
theorem original_outer_H1_glued_extension (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (hsmall : ell * Real.cosh R ≤ (2 * Real.exp 1)⁻¹)
    (v : Plane → ℂ) (hv : ContDiff ℝ 1 v) (hp : cylinderPeriodic v) :
    ∃ f gx gy : Plane → ℂ,
      WeakGradientOn (openCylinder 0 (R + 1)) f gx gy ∧
      cylinderPeriodic f ∧ MemLp f 2 (modeCellMeasure 0 (R + 1)) ∧
      (∀ p : Plane, R < p.1 → f p = v p) ∧
      Integrable (cylinderWeakPhysicalDensity ell gx gy) (modeCellMeasure 0 (R + 1)) ∧
      (∫ p, cylinderWeakPhysicalDensity ell gx gy p ∂modeCellMeasure 0 (R + 1)) ≤
        3 * physicalCylinderEnergy ell R (R + 1) v := by
  have hperiod (r : ℝ) : v (r, 1) = v (r, 0) := by simpa only [zero_add] using hp r 0
  obtain ⟨f, gx, gy, qL, htr, _hconv, hI, hE⟩ :=
    original_outer_H1_extension_energy ell R hell hR hsmall v hv hperiod
  have hweak := ApprovedClassical.cylinder_h1_completion_gluing.2 0 R (R + 1)
    hR (by linarith) f gx gy v (cylinderDX v) (cylinderDY v)
      qL (fun theta => v (R, theta)) (fun theta => v (R, theta))
      (fun theta => v (R + 1, theta)) htr
      (C1_periodic_hasCylinderH1Traces R (R + 1) v hv hp) (EventuallyEq.refl _ _)
  have ht := htr
  rcases ht with ⟨_, hpf, _, _, hf, _, _, _, _, _⟩
  have hmass := cylinderGlue_memLp 0 R (R + 1) hR.le (by linarith) f v hf
    (continuous_memLp_modeCell R (R + 1) v hv.continuous)
  let dx := cylinderGlue R gx (cylinderDX v)
  let dy := cylinderGlue R gy (cylinderDY v)
  have hdL : cylinderWeakPhysicalDensity ell dx dy =ᵐ[modeCellMeasure 0 R]
      cylinderWeakPhysicalDensity ell gx gy := by
    filter_upwards [cylinderGlue_ae_left 0 R gx (cylinderDX v),
      cylinderGlue_ae_left 0 R gy (cylinderDY v)] with p hx hy
    simp only [cylinderWeakPhysicalDensity, dx, dy, hx, hy]
  have hdR : cylinderWeakPhysicalDensity ell dx dy =ᵐ[modeCellMeasure R (R + 1)]
      cylinderWeakPhysicalDensity ell (cylinderDX v) (cylinderDY v) := by
    filter_upwards [cylinderGlue_ae_right R (R + 1) gx (cylinderDX v),
      cylinderGlue_ae_right R (R + 1) gy (cylinderDY v)] with p hx hy
    simp only [cylinderWeakPhysicalDensity, dx, dy, hx, hy]
  have hIL := hI.congr hdL.symm
  have hxv : Continuous (cylinderDX v) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hyv : Continuous (cylinderDY v) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hIR := (cylinderWeakPhysicalDensity_integrable ell R (R + 1) hell.ne' _ _ hxv hyv).congr
    hdR.symm
  refine ⟨cylinderGlue R f v, dx, dy, hweak, ?_, hmass, ?_, ?_, ?_⟩
  · intro r theta
    unfold cylinderGlue
    split_ifs <;> simp only [hpf r theta, hp r theta]
  · intro p hpr
    exact ite_eq_right (not_le.mpr hpr)
  · rw [modeCellMeasure_split 0 R (R + 1) hR.le (by linarith)]
    exact hIL.add_measure hIR
  · rw [modeCellMeasure_split 0 R (R + 1) hR.le (by linarith),
      integral_add_measure hIL hIR, integral_congr_ae hdL, integral_congr_ae hdR,
      cylinder_C1_physical_energy ell R (R + 1) hell.ne' (by linarith) v hv]
    linarith

end WP.V5.Stage1.FermiCollar
