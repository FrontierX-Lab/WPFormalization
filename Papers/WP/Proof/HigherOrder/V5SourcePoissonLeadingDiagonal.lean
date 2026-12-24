import Papers.WP.Proof.HigherOrder.V5PoissonOverlapParameterDomain
import Papers.WP.Proof.HigherOrder.V5PositiveComplexSquareBranch

set_option maxHeartbeats 4800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining WP.V5.Task2.HigherOrder.Remaining2
open WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma source_complexEuler_physical (p : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc) (x : ℝ) (hx : x ∈ Ioo (0:ℝ) xCritical) :
    complexEuler S (x:ℂ)=(Psi x:ℂ) := by
  have hSa := hsource.2.2.2.2.1 (x:ℂ) (hsource.2.2.2.1 x ⟨hx.1.le,hx.2⟩)
  have hSr : (fun t : ℝ => S (t:ℂ))=ᶠ[𝓝 x] (fun t : ℝ => (extractionS t:ℂ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact (hsource.2.2.2.2.2.2.2.2.2.2.2.2 t ⟨ht.1.le,ht.2⟩).1
  exact (physical_phase_correction_of_trace S x hx hSa hSr).1

/-- The ordinary Poisson change of variables has the positive diagonal
Jacobian on the ENTIRE selected real source interval. Positivity is continued
from zero by IVT and the actual nonzero Jacobian-square identity. -/
lemma source_poisson_phase_leading_diagonal (p : ℕ) (Ω U : Set ℂ)
    (S Bc Yc xν Qν : ℂ → ℂ) (Z : ℂ × ℂ → ℂ) (R rsrc ν0 : ℝ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (hOrd : OrdinaryOriginPhaseData p S Bc xν Qν Z R rsrc)
    (hν0R : ν0 < R)
    (hTrace : ∀ ν ∈ Icc (0:ℝ) ν0,xν (ν:ℂ)=(XR (densityY (2*ν)):ℂ)) :
    ∀ ν ∈ Ioc (0:ℝ) ν0, phaseAmplitude Z (fun _ : ℂ => 1) ((ν:ℂ),(ν:ℂ))=
      (Real.sqrt (ν/euler Psi (XR (densityY (2*ν)))):ℂ) := by
  rcases hOrd with ⟨hR,_hrsrc,_hrxc,_hSb,_hBcb,_hxa,_hQa,hZa,hqA,_hS0,_hSd,_hBc0,_hx0,_hxd,_hQ0,_hTrace,haxes,hphase⟩
  let J : ℝ → ℂ := fun ν => phaseAmplitude Z (fun _ : ℂ => 1) ((ν:ℂ),(ν:ℂ))
  have hνR (ν : ℝ) (hν : ν ∈ Icc (0:ℝ) ν0) : ‖(ν:ℂ)‖ < R := by
    rw [Complex.norm_of_nonneg hν.1]
    exact hν.2.trans_lt hν0R
  have hJ : ContinuousOn J (Icc (0:ℝ) ν0) := by
    intro ν hν
    have hn := hνR ν hν
    have hv : ((ν:ℂ),(ν:ℂ)) ∈ Metric.ball (0:ℂ) R ×ˢ Metric.ball (0:ℂ) R := by
      constructor <;> simpa only [Metric.mem_ball,dist_zero_right] using hn
    have hAmp : AnalyticAt ℂ (phaseAmplitude Z (fun _ : ℂ => 1)) ((ν:ℂ),(ν:ℂ)) := by
      change AnalyticAt ℂ (fun v : ℂ × ℂ => (1:ℂ)*deriv (fun u => Z (u,v.2)) v.1/phaseQuotient Z v.1 v.2) _
      simp only [one_mul]
      exact (sliceDeriv_analyticAt Z ((ν:ℂ),(ν:ℂ)) (hZa _ hv)).div (hqA _ hv) (hphase _ _ hn hn).1
    have hDiag := hAmp.comp (f := fun z : ℂ => (z,z)) (x := (ν:ℂ)) (analyticAt_id.prod analyticAt_id)
    exact (hDiag.continuousAt.comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hn0 : ‖(0:ℂ)‖ < R := by simpa only [norm_zero] using hR
  have hZ0 : Z 0=0 := (haxes 0 hn0).2.2.2.1
  have hq0 : phaseQuotient Z 0 0 ≠ 0 := (hphase 0 0 hn0 hn0).1
  have hJ0 : J 0=1 := by
    change phaseAmplitude Z (fun _ : ℂ => 1) (0:ℂ × ℂ)=1
    exact phaseAmplitude_at_origin Z (fun _ : ℂ => 1) hZ0 hq0
  have hSquare (ν : ℝ) (hν : ν ∈ Ioc (0:ℝ) ν0) :
      (J ν)^2=((ν/euler Psi (XR (densityY (2*ν))):ℝ):ℂ) := by
    let x : ℝ := XR (densityY (2*ν))
    have hx : x ∈ Ioo (0:ℝ) xCritical := (physicalDensitySaddle_spec ν hν.1).1
    have hn := hνR ν ⟨hν.1.le,hν.2⟩
    have hνn : (ν:ℂ) ≠ 0 := by exact_mod_cast hν.1.ne'
    have hxν := hTrace ν ⟨hν.1.le,hν.2⟩
    let z : ℂ → ℂ := fun u => Z (u,(ν:ℂ))
    have hv : ((ν:ℂ),(ν:ℂ)) ∈ Metric.ball (0:ℂ) R ×ˢ Metric.ball (0:ℂ) R := by
      constructor <;> simpa only [Metric.mem_ball,dist_zero_right] using hn
    have hz : AnalyticAt ℂ z (ν:ℂ) := (hZa _ hv).comp
      (f := fun u : ℂ => (u,(ν:ℂ))) (x := (ν:ℂ)) (analyticAt_id.prod analyticAt_const)
    have hzv : z (ν:ℂ)=(x:ℂ) := (haxes _ hn).2.2.2.2.trans hxν
    have hst : (x:ℂ)*deriv S (x:ℂ)=(ν:ℂ) := by simpa only [hxν] using (haxes _ hn).1
    have hSx := hsource.2.2.2.2.1 (x:ℂ) (hsource.2.2.2.1 x ⟨hx.1.le,hx.2⟩)
    have hph : ∀ᶠ u : ℂ in 𝓝 (ν:ℂ),S (z u)-u-(ν:ℂ)*Complex.log (z u/u)=
        S (xν (ν:ℂ))-(ν:ℂ)+(ν:ℂ)*Complex.log (Qν (ν:ℂ)) := by
      have hνb : (ν:ℂ) ∈ Metric.ball (0:ℂ) R := by simpa only [Metric.mem_ball,dist_zero_right] using hn
      filter_upwards [Metric.isOpen_ball.mem_nhds hνb,eventually_ne_nhds hνn] with u hu hun
      have hp := (hphase u (ν:ℂ) (by simpa only [Metric.mem_ball,dist_zero_right] using hu) hn).2.2
      simpa only [phaseQuotient,ite_eq_right hun] using hp
    have he : (fun t : ℝ => (t:ℂ)*deriv S (t:ℂ))=ᶠ[𝓝 x] (fun t : ℝ => (Psi t:ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
      exact source_complexEuler_physical p Ω U S Bc Yc hsource t ht
    have hsq := poisson_phase_diagonal_jacobian_square S z ν x _ hν.1 hx hSx hz hzv hst hph he
    have hJe : J ν=(ν:ℂ)*deriv z (ν:ℂ)/(x:ℂ) := by
      simp only [J,phaseAmplitude,one_mul,phaseQuotient,ite_eq_right hνn]
      rw [show Z ((ν:ℂ),(ν:ℂ))=(x:ℂ) from hzv]
      change deriv z (ν:ℂ)/((x:ℂ)/(ν:ℂ))=(ν:ℂ)*deriv z (ν:ℂ)/(x:ℂ)
      field_simp
    rw [hJe]
    exact hsq
  have hPositive : ∀ ν ∈ Icc (0:ℝ) ν0,0 < (J ν).re := by
    apply positive_complex_square_branch J ν0 hJ hJ0
    intro ν hν
    rw [hSquare ν hν,Complex.ofReal_re]
    have hx := (physicalDensitySaddle_spec ν hν.1).1
    exact div_pos hν.1 (mul_pos hx.1 (Psi_deriv_pos_interior _ ⟨hx.1.le,hx.2⟩))
  intro ν hν
  exact complex_eq_sqrt_of_square (J ν) _ (hPositive ν ⟨hν.1.le,hν.2⟩) (hSquare ν hν)

end WP.HigherOrder.V5
