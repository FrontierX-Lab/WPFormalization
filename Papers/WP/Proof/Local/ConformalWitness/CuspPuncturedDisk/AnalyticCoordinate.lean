import Papers.WP.Proof.Local.ConformalWitness.CuspPuncturedDisk.ActualCuspDisk
import Papers.WP.Proof.Geometry.HyperbolicSmooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

noncomputable section
open Set Complex Topology Filter
open scoped UpperHalfPlane MatrixGroups Manifold ContDiff

namespace WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

/-- A genuine analytic inverse germ of the fixed exponential coordinate.
The derivative is calculated and proved nonzero, rather than postulated. -/
theorem exists_analytic_q_inverse (h : ℝ) (hh : h ≠ 0) (z : ℂ) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L (Function.Periodic.qParam h z) ∧
      L (Function.Periodic.qParam h z) = z ∧
      ∀ᶠ w in 𝓝 (Function.Periodic.qParam h z), Function.Periodic.qParam h (L w) = w := by
  let c : ℂ := 2 * Real.pi * I / h
  have hc : c ≠ 0 := div_ne_zero
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)
    (Complex.ofReal_ne_zero.mpr hh)
  have hd : HasStrictDerivAt (Function.Periodic.qParam h)
      (Function.Periodic.qParam h z * c) z := by
    convert ((hasStrictDerivAt_id z).const_mul c).cexp using 1 <;>
      simp [Function.Periodic.qParam, c, mul_one, div_mul_eq_mul_div]
    rfl
  have ha : AnalyticAt ℂ (Function.Periodic.qParam h) z :=
    (Function.Periodic.contDiff_qParam (h := h) ω).contDiffAt.analyticAt
  have hder : deriv (Function.Periodic.qParam h) z ≠ 0 := by
    rw [hd.hasDerivAt.deriv]
    exact mul_ne_zero (Function.Periodic.qParam_ne_zero z) hc
  refine ⟨ha.hasStrictDerivAt.localInverse _ _ _ hder,
    ha.analyticAt_localInverse hder, ?_, ?_⟩
  · exact HasStrictFDerivAt.localInverse_apply_image ..
  · exact HasStrictDerivAt.eventually_right_inverse ..

/-- Holomorphicity in the ORIGINAL complex charts of the upper half-plane. -/
theorem analytic_upstairsCuspQ (P : SL(2, ℝ)) (q : ℝ) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (upstairsCuspQ P q) := by
  have hP : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun u : ℍ => P⁻¹ • u) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P⁻¹) (by simp)
  exact (Function.Periodic.contDiff_qParam (h := |q|) ω).contMDiff.comp
    (UpperHalfPlane.contMDiff_coe.comp hP)

/-- The fixed actual disk-to-Q parameterization has a holomorphic extension
germ at EVERY point of its punctured disk. No compactness/finite area or
alternative complex structure on Q is used. -/
theorem cuspDiskInclusion_bianalytic_germs (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (P : SL(2, ℝ)) (q : ℝ)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (hq : q ≠ 0) (e : ℝ) (he : 0 < e) (w : PuncturedDisk (cuspDiskRadius e)) :
    ∃ (f : ℂ → OrbitSurface Γ) (g : OrbitSurface Γ → ℂ),
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f w.val ∧
      ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g (cuspDiskInclusion Γ γ P q hform hq e he w) ∧
      ∀ᶠ v in 𝓝 w.val, ∀ hv : v ≠ 0 ∧ ‖v‖ < cuspDiskRadius e,
        f v = cuspDiskInclusion Γ γ P q hform hq e he ⟨v, hv⟩ ∧
        g (cuspDiskInclusion Γ γ P q hform hq e he ⟨v, hv⟩) = v := by
  let z : ℂ := Function.Periodic.invQParam |q| w.val
  have hz : 0 < z.im := Function.Periodic.im_invQParam_pos_of_norm_lt_one
    (abs_pos.mpr hq) (w.property.2.trans (cuspDiskRadius_lt_one e he)) w.property.1
  have hzw : Function.Periodic.qParam |q| z = w.val :=
    Function.Periodic.qParam_right_inv (abs_ne_zero.mpr hq) w.property.1
  obtain ⟨L, hLa, hLz, hLr⟩ := exists_analytic_q_inverse |q| (abs_ne_zero.mpr hq) z
  rw [hzw] at hLa hLz hLr
  let f : ℂ → OrbitSurface Γ := fun v => OrbitSurface.projection Γ (P • UpperHalfPlane.ofComplex (L v))
  have hLy : 0 < (L w.val).im := by rw [hLz]; exact hz
  have hLmd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω L w.val := hLa.contDiffAt.contMDiffAt
  have hH := (UpperHalfPlane.contMDiffAt_ofComplex hLy).comp w.val hLmd
  have hP : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω (fun u : ℍ => P • u) :=
    UpperHalfPlane.contMDiff_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp)
  have hfa : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f w.val :=
    (OrbitSurface.analytic_projection Γ _).comp w.val ((hP _).comp w.val hH)
  have hpos : ∀ᶠ v in 𝓝 w.val, 0 < (L v).im :=
    hLa.continuousAt.eventually ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hLy)
  have hfgerm : ∀ᶠ v in 𝓝 w.val, ∀ hv : v ≠ 0 ∧ ‖v‖ < cuspDiskRadius e,
      f v = cuspDiskInclusion Γ γ P q hform hq e he ⟨v, hv⟩ := by
    filter_upwards [hLr, hpos] with v hvL hvpos
    intro hv
    let u : ℍ := P • UpperHalfPlane.ofComplex (L v)
    have hu : upstairsCuspQ P q u = v := by
      change Function.Periodic.qParam |q| (P⁻¹ • (P • UpperHalfPlane.ofComplex (L v)) : ℍ) = v
      rw [inv_smul_smul, UpperHalfPlane.ofComplex_apply_of_im_pos hvpos]
      exact hvL
    have hcu : OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) u ∈ cyclicCusp γ e := by
      apply (cyclicCusp_iff_disk_radius P γ q hform hq e he _).mpr
      rw [parabolicDiskHomeomorph_projection, hu]
      exact hv.2
    have huD : u ∈ displacementRegion γ e := (projection_mem_cyclicCusp γ e u).mp hcu
    have hE : cyclicCuspDiskHomeomorph P γ q hform hq e he
        ⟨OrbitSurface.projection (Subgroup.zpowers (γ : SL(2, ℝ))) u, hcu⟩ = ⟨v, hv⟩ := by
      apply Subtype.ext
      exact (cyclicCuspDiskHomeomorph_projection P γ q hform hq e he u huD).trans hu
    change OrbitSurface.projection Γ u = _
    rw [← hE]
    exact (cuspDiskInclusion_projection Γ γ P q hform hq e he u huD).symm

  let u : ℂ → ℍ := fun v => P • UpperHalfPlane.ofComplex (L v)
  let l := OrbitSurface.localInverse Γ (u w.val)
  let g : OrbitSurface Γ → ℂ := upstairsCuspQ P q ∘ l
  have hfw : f w.val = cuspDiskInclusion Γ γ P q hform hq e he w :=
    hfgerm.self_of_nhds w.property
  have hsource : cuspDiskInclusion Γ γ P q hform hq e he w ∈ l.source := by
    rw [← hfw]
    exact (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.apply_self_mem_localInverseAt_source
  have hga : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω g
      (cuspDiskInclusion Γ γ P q hform hq e he w) :=
    (analytic_upstairsCuspQ P q _).comp _ (OrbitSurface.analyticAt_localInverse Γ _ hsource)
  have hucont : ContinuousAt u w.val := ((hP _).comp w.val hH).continuousAt
  have htarget : ∀ᶠ v in 𝓝 w.val, u v ∈ l.target :=
    hucont.eventually (l.open_target.mem_nhds
      (OrbitSurface.projection_isCoveringMap Γ).isLocalHomeomorph.self_mem_localInverseAt_target)
  refine ⟨f, g, hfa, hga, ?_⟩
  filter_upwards [hfgerm, hLr, hpos, htarget] with v hvF hvL hvpos hvtarget
  intro hv
  refine ⟨hvF hv, ?_⟩
  rw [← hvF hv]
  change upstairsCuspQ P q (l (OrbitSurface.projection Γ (u v))) = v
  have hlocal : l (OrbitSurface.projection Γ (u v)) = u v := by
    simpa only [l, OrbitSurface.localInverse_symm] using l.right_inv hvtarget
  rw [hlocal]
  change Function.Periodic.qParam |q| (P⁻¹ • (P • UpperHalfPlane.ofComplex (L v)) : ℍ) = v
  rw [inv_smul_smul, UpperHalfPlane.ofComplex_apply_of_im_pos hvpos]
  exact hvL

end WP.V5.Local.ConformalWitness.CuspPuncturedDisk
