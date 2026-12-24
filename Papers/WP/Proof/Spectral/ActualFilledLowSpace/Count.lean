import Papers.WP.Proof.Spectral.ActualFilledLowSpace.WeakTransport
import Papers.WP.Proof.Spectral.ActualFilledLowSpace.MassDetection
import Papers.WP.Proof.Geometry.ActualModifiedLocalModels.GlobalCurvature

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledLowSpace
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.RawLowSpace WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.FilledLinearH1
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.ModifiedArea WP.V5.Spectral.WeakRealForm
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.ShortCollarSelection WP.V5.Task2.CriticalMoving WP.V5.Geometry.ConformalNormal
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

/-- Actual deterministic appO Step1--2 join. The genuine uniform
injectivity obligation remains EXPLICIT until its separate OWN producer
is supplied. Curvature, geometry, full raw low-space, weak H1, all-vector
Rayleigh, mass injection, full multiplicity and the constant cancellation
are all produced internally. ONE B,s0 before ALL source genus/cusp data. -/
theorem actual_low_count_bound_of_injectivity (eps:ℝ) (heps:0 < eps) :
    ∃B s0:ℝ,0 < B ∧ 0 < s0 ∧
      ∀(Gamma:SurfaceGroup)(n:ℕ)(C:LabelledCuspGeometry Gamma n),
        letI : DiscreteTopology C.lift.group:=C.discrete
        letI : IsCancelSMul C.lift.group ℍ:=C.free
        ∀(hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group)),
          ENNReal.ofReal eps<globalInjectivityRadius (actualWeight C) →
          ∀t∈Ioc (0:ℝ) s0,
            (ActualOperator.lowEnergyMeasure C.lift.group hG {e|e.val ≤ t}).toReal≤
              B*(filledModifiedMeasure C univ).toReal*Real.sqrt t := by
  obtain ⟨K,hK,hcurv⟩:=WP.V5.Spectral.ModifiedLocalModels.actual_original_curvature_uniform
  obtain ⟨A,r,hA,hr,hBound⟩:=bounded_geometry_complex_real_form_bound K eps hK.le heps
  refine ⟨A*Real.sqrt 18,min (1/16) (r/18),mul_pos hA (Real.sqrt_pos.mpr (by norm_num)),
    lt_min (by norm_num) (div_pos hr (by norm_num)),?_⟩
  intro Gamma n C
  let : DiscreteTopology C.lift.group:=C.discrete
  let : IsCancelSMul C.lift.group ℍ:=C.free
  let : MeasurableSpace (FilledPoint C.lift.group):=borel _
  let : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩
  let : CompactSpace (FilledPoint C.lift.group):=normal_source_filling_compact C
  intro hG hinj t ht
  let root:=oldPoint C.lift.group (OrbitSurface.projection C.lift.group UpperHalfPlane.I)
  let X:=sourcePointed C root
  let G:=sourceGeometry C root
  let : CompactSpace X:=inferInstanceAs (CompactSpace (FilledPoint C.lift.group))
  let : ConnectedSpace X:=inferInstanceAs (ConnectedSpace (FilledPoint C.lift.group))
  let S:=filledLowSpace C hG t
  have hsmall:t ≤ 1/16:=ht.2.trans (min_le_left _ _)
  have htr:18*t ≤ r:=by
    have hb:=ht.2.trans (min_le_right (1/16:ℝ) (r/18))
    linarith
  have hGcurv:∀i z,letI:=G.charts
      z∈(G.atlas.chart i).target → |localCurvature G.weight i z|≤K := by
    intro i z hz
    exact hcurv Gamma n C (chartBase C i) z hz
  have hh:=hBound X G hGcurv hinj S (filledLowSpace_conjugate C hG t)
    (lowDerivative C hG t (1,0)) (lowDerivative C hG t (0,1))
    (actual_low_real_form_h1 C hG root t ht.1.le) (realPart_mass_detect C hG root t)
    (18*t) ⟨mul_pos (by norm_num) ht.1,htr⟩
    (actual_low_real_form_rayleigh C hG root t ht.1.le hsmall)
  have hc:=congrArg ENNReal.toReal (filledLowSpace_dimension_minus_one_eq_original_count C hG t)
  simp only [ENNReal.toReal_natCast] at hc
  rw [hc] at hh
  change (ActualOperator.lowEnergyMeasure C.lift.group hG {e|e.val ≤ t}).toReal≤
    A*(areaMeasure (actualWeight C) univ).toReal*Real.sqrt (18*t) at hh
  rw [actual_weight_area_eq_modified_measure C] at hh
  calc
    _ ≤ _:=hh
    _ = (A*Real.sqrt 18)*(filledModifiedMeasure C univ).toReal*Real.sqrt t := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤18)]
      ring
end WP.V5.Spectral.FilledLowSpace
