import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.ConjugatedCollarEnergy
import Papers.WP.Proof.Geometry.ActualSimpleCollarArea

/-! The genuine simple-loop collar supplies the geometric injectivity used by
the energy theorem. No new injectivity, primitivity or energy field is assumed.
The frame and physical length are the original constructed ones. -/

noncomputable section

open MeasureTheory Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.External.ShortLoopStraighteningGeometry

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Axial.Classification Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.V5.Task2.CriticalMoving

theorem cyclic_coordinates_conjugated_fermi (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (ell r theta : ℝ) :
    coordinates A hA (conjugator A hA • fermiPoint r (ell * theta)) =
      (Real.sinh r, ell * theta - Real.log (Real.cosh r)) := by
  change planeCoordinates ((conjugator A hA)⁻¹ •
    (conjugator A hA • fermiPoint r (ell * theta))) = _
  rw [inv_smul_smul]
  apply Prod.ext
  · exact fermiPoint_slope r (ell * theta)
  · change Real.log (Real.exp (ell * theta) / Real.cosh r) = _
    rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt (Real.cosh_pos _)), Real.log_exp]

theorem conjugated_fermi_axis_distance (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (ell r theta : ℝ) :
    infDist (conjugator A hA • fermiPoint r (ell * theta)) (range (hyperbolicAxis A hA)) =
      |r| := by
  rw [infDist_hyperbolicAxis, cyclic_coordinates_conjugated_fermi]
  dsimp only
  rw [Real.abs_sinh, Real.arsinh_sinh]

/-- Half-open physical period strips are genuinely injective for the original
simple loop. The proof uses its actual cyclic identification theorem, not a
separation premise, primitive-choice field or a changed period normalization. -/
theorem actual_simple_collar_period_strip_injective
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (gamma : Γ) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (R : ℝ) (hwidth : R ≤ Real.arsinh
      (1 / Real.sinh (translationLength (gamma : SL(2, ℝ)) / 2))) :
    InjOn (OrbitSurface.projection Γ)
      (conjugatedFermiPeriodStrip (conjugator gamma hgamma)
        (translationLength (gamma : SL(2, ℝ))) R) := by
  let ell := translationLength (gamma : SL(2, ℝ))
  have hell : 0 < ell := translationLength_pos gamma hgamma
  intro z hz w hw heq
  obtain ⟨v, ⟨p, hp, rfl⟩, rfl⟩ := hz
  obtain ⟨v, ⟨q, hq, rfl⟩, rfl⟩ := hw
  obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp heq
  change (b : SL(2, ℝ)) •
    (conjugator gamma hgamma • fermiPoint p.1 (ell * p.2)) =
      conjugator gamma hgamma • fermiPoint q.1 (ell * q.2) at hb
  have hzp : infDist (conjugator gamma hgamma • fermiPoint p.1 (ell * p.2))
      (range (hyperbolicAxis gamma hgamma)) <
      Real.arsinh (1 / Real.sinh (ell / 2)) := by
    rw [conjugated_fermi_axis_distance]
    exact (abs_lt.mpr hp.1).trans_le hwidth
  have hzq : infDist (conjugator gamma hgamma • fermiPoint q.1 (ell * q.2))
      (range (hyperbolicAxis gamma hgamma)) <
      Real.arsinh (1 / Real.sinh (ell / 2)) := by
    rw [conjugated_fermi_axis_distance]
    exact (abs_lt.mpr hq.1).trans_le hwidth
  obtain ⟨n, hn⟩ := simple_lift_collar_identification_is_power Γ f hf F hF
    gamma hend hgamma b _ hzp (by rw [hb]; exact hzq)
  rw [hn] at hb
  change ((gamma : SL(2, ℝ)) ^ n) •
    (conjugator gamma hgamma • fermiPoint p.1 (ell * p.2)) =
    conjugator gamma hgamma • fermiPoint q.1 (ell * q.2) at hb
  have hc := congrArg (coordinates gamma hgamma) hb
  rw [coordinates_zpow, cyclic_coordinates_conjugated_fermi,
    cyclic_coordinates_conjugated_fermi] at hc
  have hrad := congrArg (fun x : ℝ × ℝ => x.1) hc
  have hr : p.1 = q.1 := Real.sinh_injective hrad
  have hangle := congrArg (fun x : ℝ × ℝ => x.2) hc
  dsimp only at hangle
  rw [hr] at hangle
  have hlin : ell * (p.2 + (n : ℝ) - q.2) = 0 := by nlinarith only [hangle]
  have hshift : p.2 + (n : ℝ) = q.2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left (ne_of_gt hell))
  have hlo : (-1 : ℝ) < (n : ℝ) := by linarith [hp.2.2, hq.2.1]
  have hhi : (n : ℝ) < 1 := by linarith [hp.2.1, hq.2.2]
  have hnlo : (-1 : ℤ) < n := by exact_mod_cast hlo
  have hnhi : n < 1 := by exact_mod_cast hhi
  have hnzero : n = 0 := by omega
  simpa only [hnzero, zpow_zero, one_smul] using hb

/-- The C1 M.6 lower bound for the original actual simple-loop collar, with no
remaining injectivity input and with the original physical length and area. -/
theorem actual_simple_loop_collar_energy_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℝ)
    (hu : ContDiffOn ℝ 1 (realComplexLift Γ u) UpperHalfPlane.upperHalfPlaneSet)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (gamma : Γ) (hend : F 1 = (gamma : SL(2, ℝ)) • F 0)
    (hgamma : 2 < |Matrix.trace (gamma : SL(2, ℝ)).val|)
    (R : ℝ) (hR : 0 < R) (hwidth : R ≤ Real.arsinh
      (1 / Real.sinh (translationLength (gamma : SL(2, ℝ)) / 2))) :
    let ell := translationLength (gamma : SL(2, ℝ))
    let A := conjugator gamma hgamma
    conductance ell R *
      (angularAverage (conjugatedFermiPullback Γ u A ell) R -
        angularAverage (conjugatedFermiPullback Γ u A ell) (-R)) ^ 2 ≤
      ∫ p in OrbitSurface.projection Γ '' conjugatedFermiPeriodStrip A ell R,
        surfaceGradientDensity Γ u hu p ∂OrbitSurface.area Γ := by
  apply actual_conjugated_period_strip_energy_bound Γ u hu _ _ R
    (translationLength_pos gamma hgamma) hR
  exact actual_simple_collar_period_strip_injective Γ f hf F hF gamma hend hgamma R hwidth

end WP.V5.Stage1.FermiCollar
