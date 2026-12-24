import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.ActualPeriodStripEnergy

/-! An arbitrary actual SL frame, on the SAME original orbit surface and area.
The coordinate change and cotangent-energy transformation are proved. Only
the independent geometric injectivity of the specified period strip is passed.
-/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving

def conjugatedFermiPullback (Γ : Subgroup SL(2, ℝ)) (u : ActualPDE.Surface Γ → ℝ)
    (A : SL(2, ℝ)) (ell : ℝ) (p : ℝ × ℝ) : ℝ :=
  u (OrbitSurface.projection Γ (A • fermiPoint p.1 (ell * p.2)))

def conjugatedFermiPeriodStrip (A : SL(2, ℝ)) (ell R : ℝ) : Set ℍ :=
  (fun z : ℍ => A • z) '' fermiPeriodStrip ell R

/-- The physical full-collar estimate in an arbitrary actual frame, integrated
against the original quotient area and the original function's genuine energy. -/
theorem actual_conjugated_period_strip_energy_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (A : SL(2, ℝ)) (ell R : ℝ) (hell : 0 < ell) (hR : 0 < R)
    (hinj : InjOn (OrbitSurface.projection Γ) (conjugatedFermiPeriodStrip A ell R)) :
    conductance ell R *
      (angularAverage (conjugatedFermiPullback Γ u A ell) R -
        angularAverage (conjugatedFermiPullback Γ u A ell) (-R)) ^ 2 ≤
      ∫ p in OrbitSurface.projection Γ '' conjugatedFermiPeriodStrip A ell R,
        surfaceGradientDensity Γ u hu p ∂OrbitSurface.area Γ := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ A
  let F := realComplexLift Γ u
  let G := F ∘ moebiusComplex g
  let q := G ∘ Complex.equivRealProdCLM.symm
  have hg : 0 < g.val.det := by simp [g]
  have hmob : ContDiffOn ℝ 1 (moebiusComplex g) UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have ha : ContDiffAt ℂ 1 (moebiusComplex g) z :=
      (UpperHalfPlane.analyticAt_smul hg (⟨z, hz⟩ : ℍ)).contDiffAt
    exact (ha.restrict_scalars ℝ).contDiffWithinAt
  have hG : ContDiffOn ℝ 1 G UpperHalfPlane.upperHalfPlaneSet :=
    hu.comp hmob (fun z _ => (g • UpperHalfPlane.ofComplex z).im_pos)
  have hq : ContDiffOn ℝ 1 q {p | 0 < p.2} :=
    hG.comp Complex.equivRealProdCLM.symm.contDiff.contDiffOn (fun _ hp => hp)
  have hround : q ∘ Complex.equivRealProdCLM = G := by
    funext z
    dsimp [q]
    rw [Complex.equivRealProdCLM.symm_apply_apply]
  have hpoint (z : ℍ) : hyperbolicGradientDensity q z = complexGradientDensity F (A • z) := by
    have hr := complexGradientDensity_eq_plane q z
      ((hq.differentiableOn (by norm_num)).differentiableAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds z.im_pos))
    rw [hround] at hr
    have hd : DifferentiableAt ℝ F ((g • z : ℍ) : ℂ) :=
      (hu.differentiableOn (by norm_num)).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (g • z).im_pos)
    exact hr.symm.trans (complexGradientDensity_moebius g hg z F hd)
  have hfun : (fun p => q (fermiPlane ell p)) = conjugatedFermiPullback Γ u A ell := by
    funext p
    change F (moebiusComplex g (Complex.equivRealProdCLM.symm (fermiPlane ell p))) = _
    change F (moebiusComplex g ((fermiPoint p.1 (ell * p.2)) : ℂ)) = _
    simp only [moebiusComplex, UpperHalfPlane.ofComplex_apply]
    exact realComplexLift_projection Γ u (A • fermiPoint p.1 (ell * p.2))
  have h := actual_hyperbolic_collar_energy_bound q hq ell R hell hR
  rw [hfun, Measure.restrict_congr_set (physicalCollarSet_ae_eq_periodStrip ell R hell)] at h
  have he : MeasurableEmbedding (fun z : ℍ => A • z) :=
    (Homeomorph.smul A).measurableEmbedding
  have hmeas : MeasurableSet (conjugatedFermiPeriodStrip A ell R) :=
    he.measurableSet_image.mpr (measurableSet_fermiPeriodStrip ell R hell)
  have hp := actual_injective_piece_energy_integral Γ u hu hmeas hinj
  have hmp : MeasurePreserving (fun z : ℍ => A • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A) volume
  have hc := hmp.setIntegral_image_emb he (complexGradientDensity F) (fermiPeriodStrip ell R)
  apply h.trans
  rw [hp]
  change (∫ z in fermiPeriodStrip ell R, hyperbolicGradientDensity q z) ≤
    ∫ z in (fun z : ℍ => A • z) '' fermiPeriodStrip ell R, complexGradientDensity F z
  rw [hc]
  apply le_of_eq
  exact integral_congr_ae (Filter.Eventually.of_forall hpoint)

end WP.V5.Stage1.FermiCollar
