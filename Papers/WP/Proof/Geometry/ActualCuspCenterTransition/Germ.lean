import Papers.WP.Proof.Geometry.ActualCuspCenterTransition.Continuous

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspCenterTransition
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.SourceCuspFilling
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.CuspDepthTransition WP.V5.Task2.CriticalMoving Set Filter
open scoped UpperHalfPlane MatrixGroups _root_.Topology Manifold ContDiff

variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free

/-- Holomorphicity on the puncture is PROVED from the two original
analytic inverse germs and exact SAME quotient-point dictionary. -/
theorem complexTransition_analyticAt_puncture (j:Fin C.atlas.count) (e:ℝ)
    (he:0<e) (hes:e≤1/4) (w:PuncturedDisk (cuspDiskRadius e)):
    AnalyticAt ℂ (complexTransition C j e he hes) w.val:=by
  let c:=sourceCuspEquiv C j
  let t:=sourceClassTransition C j e he hes w
  obtain ⟨fS,gS,hfS,_hgS,hsgerm⟩:=cuspDiskInclusion_bianalytic_germs C.lift.group
    (C.atlas.generator j) (C.atlas.scaling j) 1 (generator_signed_frame C j) one_ne_zero e he w
  obtain ⟨fT,gT,_hfT,hgT,htgerm⟩:=cuspDiskInclusion_bianalytic_germs C.lift.group
    (cuspClassPrimitive C.lift.group c).val (cuspClassFrame C.lift.group c)
    (cuspClassShift C.lift.group c) (cuspClassFrame_form C.lift.group c)
    (cuspClassShift_ne_zero C.lift.group c) e he t
  have hfw:fS w.val=classDiskMap C.lift.group e he c t:=
    ((hsgerm.self_of_nhds) w.property).1.trans (sourceClassTransition_point C j e he hes w).symm
  have hgc:ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω gT (fS w.val):=by
    rw [hfw]
    exact hgT
  have ha:AnalyticAt ℂ (gT ∘ fS) w.val:=(hgc.comp w.val hfS).contDiffAt.analyticAt
  have hcont:=complexTransition_continuousAt_puncture C j e he hes w.val w.property
  have htend:Tendsto (complexTransition C j e he hes) (𝓝 w.val) (𝓝 t.val):=by
    rw [←complexTransition_of_mem C j e he hes w.val w.property]
    exact hcont.tendsto
  have hpull:=htend.eventually htgerm
  have hopen:IsOpen {z:ℂ|z≠0 ∧ ‖z‖<cuspDiskRadius e}:=
    isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)
  apply ha.congr
  filter_upwards [hsgerm,hpull,hopen.mem_nhds w.property] with z hsz htz hz
  have htzval:complexTransition C j e he hes z≠0 ∧
      ‖complexTransition C j e he hes z‖<cuspDiskRadius e:=by
    rw [complexTransition_of_mem C j e he hes z hz]
    exact (sourceClassTransition C j e he hes ⟨z,hz⟩).property
  have hpoint:classDiskMap C.lift.group e he c
      ⟨complexTransition C j e he hes z,htzval⟩=
      cuspDiskInclusion C.lift.group (C.atlas.generator j) (C.atlas.scaling j) 1
        (generator_signed_frame C j) one_ne_zero e he ⟨z,hz⟩:=by
    have hval:(⟨complexTransition C j e he hes z,htzval⟩:PuncturedDisk (cuspDiskRadius e))=
        sourceClassTransition C j e he hes ⟨z,hz⟩:=by
      apply Subtype.ext
      exact complexTransition_of_mem C j e he hes z hz
    rw [hval]
    exact sourceClassTransition_point C j e he hes ⟨z,hz⟩
  change gT (fS z)=_
  rw [(hsz hz).1,←hpoint]
  exact (htz htzval).2

/-- The actual positive source transition is analytic at the SAME filled
zero, using the proved normalization/continuity and Mathlib removability.
This is not a C0-implies-holomorphic inference. -/
theorem complexTransition_analyticAt_zero (j:Fin C.atlas.count) (e:ℝ)
    (he:0<e) (hes:e≤1/4):AnalyticAt ℂ (complexTransition C j e he hes) 0:=by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    (complexTransition_continuousAt_zero C j e he hes)
  have hsmall:∀ᶠz:ℂ in 𝓝[≠] 0,‖z‖<cuspDiskRadius e:=
    (Metric.eventually_nhds_iff.mpr ⟨cuspDiskRadius e,cuspDiskRadius_pos e,by
      intro z hz
      simpa only [dist_zero_right] using hz⟩).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall,self_mem_nhdsWithin] with z hz hne
  exact (complexTransition_analyticAt_puncture C j e he hes ⟨z,hne,hz⟩).differentiableAt

end WP.V5.Spectral.CuspCenterTransition
