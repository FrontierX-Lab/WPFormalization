import Papers.WP.Proof.Spectral.PattersonSullivan.QuotientRadialMass
import Papers.WP.Proof.Spectral.OriginalWeakForm.OriginalActualFormDictionary
import Papers.WP.Proof.Spectral.OperatorFormCore.ActualApplication
import Papers.WP.Proof.Spectral.OperatorFormCore.Classical
import Papers.WP.Proof.Spectral.PositiveGround.BottomEigenform
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.UpperHalfPlaneL2Area

/-! The universal quarter upper bound for the original spectrum comes
from the genuine quotient radial trial in the original closed form. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Filter MeasureTheory InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal

namespace WP.V5.Spectral.PattersonSullivan

open WP.Geometry.HyperbolicModel
open WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Stage1.FermiCollar ClassicalTargets
open WP.V5.Task2.CriticalMoving ActualOperator PartialSpectral
open WP.V5.Spectral.OperatorFormCore
open WP.V5.Spectral.OriginalWeakForm

variable (G : Subgroup SL(2,ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]

theorem quotientRadialTrial_formEnergy_le {a : ℝ} (ha : (1:ℝ)/2 < a) (o : ℍ)
    (hG : GraphSingleValued (closedDifferentialGraph G)) :
    let f := fun q => (quotientRadialTrial G a o q : ℂ)
    let hf := quotientRadialTrial_memLp G ha o
    WP.V5.DenseSpectral.ActualDualEnergy.energy G hG (hf.toLp f) ≤
      ENNReal.ofReal (a^2*‖hf.toLp f‖^2) := by
  dsimp only
  let f := quotientRadialTrial G a o
  let u (q : OrbitSurface G) : ℂ := f q
  let hf : MemLp u 2 (ActualPDE.surfaceArea G) := quotientRadialTrial_memLp G ha o
  let L := originalRealLift G f
  let gx (p : Plane) : ℂ := (lineDeriv ℝ L p (1,0) : ℝ)
  let gy (p : Plane) : ℂ := (lineDeriv ℝ L p (0,1) : ℝ)
  have hL : LipschitzWith ⟨a,by linarith⟩ f :=
    quotientRadialTrial_lipschitz G (by linarith) o
  have hWeak : IsWeakGradient G u gx gy := old_opening_plane_lift_weak_gradient G hL
  have hD := upperHalfPlane_ae_of_plane_ae (old_opening_plane_lift_ae_differentiableAt G hL)
  have hM : Measurable (fun q => ENNReal.ofReal (‖u q‖^2)) :=
    ((Complex.continuous_ofReal.comp hL.continuous).norm.pow 2).measurable.ennreal_ofReal
  change WP.V5.DenseSpectral.ActualDualEnergy.energy G hG (hf.toLp u) ≤
    ENNReal.ofReal (a^2*‖hf.toLp u‖^2)
  rw [actualFormDictionary G hG u hf, weakEnergy_eq_gradientEnergy G hWeak]
  unfold gradientEnergy
  calc
    _ ≤ ∫⁻ z in OrbitSurface.fundamentalDomain G,
        ENNReal.ofReal (a^2*‖u (OrbitSurface.projection G z)‖^2) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hD] with z hz
      apply ENNReal.ofReal_le_ofReal
      have hd : DifferentiableAt ℝ L (z.re,z.im) := hz z.im_pos
      simp only [gx,gy,hd.lineDeriv_eq_fderiv,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      simpa only [originalGradientNormSq, u, Complex.norm_real,Real.norm_eq_abs,sq_abs,f,L] using
        quotientRadialTrial_gradient_le G (by linarith) o z hd
    _ = ENNReal.ofReal (a^2) * (∫⁻ q, ENNReal.ofReal (‖u q‖^2) ∂OrbitSurface.area G) := by
      simp_rw [ENNReal.ofReal_mul (sq_nonneg a)]
      have hLiftM : Measurable (fun z : ℍ => ENNReal.ofReal (‖u (OrbitSurface.projection G z)‖^2)) :=
        hM.comp (OrbitSurface.measurable_projection G)
      rw [lintegral_const_mul _ hLiftM]
      congr 1
      rw [OrbitSurface.area_eq_map_restrict G (OrbitSurface.isFundamentalDomain G),
        lintegral_map hM (OrbitSurface.measurable_projection G)]
    _ = _ := by rw [lintegral_norm_sq_eq hf,← ENNReal.ofReal_mul (sq_nonneg a)]

theorem actual_spectralBottom_mul_norm_sq_le_formEnergy [Nontrivial (ActualOperator.H G)]
    (hG : GraphSingleValued (closedDifferentialGraph G)) (u : ActualOperator.H G)
    (hu : WP.V5.DenseSpectral.ActualDualEnergy.energy G hG u < ⊤) :
    sInf (realSpectrum (laplacian G hG))*‖u‖^2 ≤
      (WP.V5.DenseSpectral.ActualDualEnergy.energy G hG u).toReal := by
  let A := laplacian G hG
  have hA := laplacian_selfAdjoint G hG
  have hP := laplacian_nonnegative G hG
  have hClosed := laplacian_isClosed G hG
  let E := WP.V5.DenseSpectral.ActualDualEnergy.energy G hG
  obtain ⟨p,hL,_hTail,hE⟩ := actual_graph_approximation_of_formCoreTarget
    OperatorFormCore.Classical.nonnegative_selfAdjoint_form_core G hG u hu
  have hV (n : ℕ) : ∃ v : A.domain, (v : ActualOperator.H G) = (p n).val.1 := by
    have hGraph : (p n).val ∈ A.graph := by
      rw [laplacian_graph G hG]
      exact (compactCoreGraph G).le_topologicalClosure (p n).property
    obtain ⟨v,hv,_⟩ := A.mem_graph_iff.mp hGraph
    exact ⟨v,hv⟩
  choose v hv using hV
  have hEq (w : A.domain) : E (w : ActualOperator.H G) =
      ENNReal.ofReal (formQuadratic A w) := by
    change dualEnergy A (w : ActualOperator.H G) = _
    refine le_antisymm
      (iSup_le fun z => ENNReal.ofReal_le_ofReal (formScore_le_quadratic A hA hP w z)) ?_
    have hSelf : formScore A (w : ActualOperator.H G) w = formQuadratic A w := by
      unfold formScore formQuadratic
      ring
    rw [← hSelf]
    exact le_iSup (fun z : A.domain => ENNReal.ofReal (formScore A (w : ActualOperator.H G) z)) w
  have hL' : Tendsto (fun n => (v n : ActualOperator.H G)) atTop (𝓝 u) := by
    simpa only [hv] using hL
  have hE' : Tendsto (fun n => formQuadratic A (v n)) atTop (𝓝 (E u).toReal) := by
    have ht : Tendsto (fun n => (E (v n : ActualOperator.H G)).toReal) atTop (𝓝 (E u).toReal) :=
      (ENNReal.tendsto_toReal hu.ne).comp (by simpa only [hv] using hE)
    have hToReal (n : ℕ) : (E (v n : ActualOperator.H G)).toReal = formQuadratic A (v n) := by
      rw [hEq,ENNReal.toReal_ofReal (show 0 ≤ formQuadratic A (v n) from hP (v n))]
    simpa only [hToReal] using ht
  have hLower (n : ℕ) : sInf (realSpectrum A) * ‖(v n : ActualOperator.H G)‖^2 ≤ formQuadratic A (v n) :=
    WP.V5.Spectral.PositiveGround.actual_spectralBottom_mul_norm_sq_le A hA hClosed hP (v n)
  exact le_of_tendsto_of_tendsto (hL'.norm.pow 2 |>.const_mul _) hE' (.of_forall hLower)

theorem actual_spectralBottom_le_quarter
    (hG : GraphSingleValued (closedDifferentialGraph G)) :
    sInf (realSpectrum (laplacian G hG)) ≤ (1:ℝ)/4 := by
  have hBound (a : ℝ) (ha : (1:ℝ)/2 < a) :
      sInf (realSpectrum (laplacian G hG)) ≤ a^2 := by
    let o := UpperHalfPlane.I
    let f (q : OrbitSurface G) : ℂ := quotientRadialTrial G a o q
    let hf : MemLp f 2 (ActualPDE.surfaceArea G) := quotientRadialTrial_memLp G ha o
    let u : ActualOperator.H G := hf.toLp f
    have hPos (q : OrbitSurface G) : 0 < ‖f q‖^2 := by
      unfold f
      rw [Complex.norm_real,Real.norm_of_nonneg (quotientRadialTrial_pos G a o q).le]
      exact sq_pos_of_pos (quotientRadialTrial_pos G a o q)
    have hNorm : 0 < ‖u‖^2 := by
      rw [show u = hf.toLp f from rfl, complexLp_norm_sq_eq_integral hf]
      have hSupp : Function.support (fun q => ‖f q‖^2) = univ :=
        eq_univ_iff_forall.mpr (fun q => (hPos q).ne')
      rw [integral_pos_iff_support_of_nonneg (fun q => (hPos q).le)
        (hf.integrable_norm_pow (p := 2) (by norm_num)),hSupp]
      have hBall : 0 < OrbitSurface.area G (Metric.ball (OrbitSurface.projection G o) 1) :=
        Metric.isOpen_ball.measure_pos _ ⟨_,Metric.mem_ball_self zero_lt_one⟩
      exact hBall.trans_le (measure_mono (subset_univ _))
    have hu₀ : u ≠ 0 := by intro he; simp [he] at hNorm
    let : Nontrivial (ActualOperator.H G) := nontrivial_of_ne u 0 hu₀
    have hE := quotientRadialTrial_formEnergy_le G ha o hG
    have hFin : WP.V5.DenseSpectral.ActualDualEnergy.energy G hG u < ⊤ :=
      hE.trans_lt ENNReal.ofReal_lt_top
    apply le_of_mul_le_mul_right _ hNorm
    exact (actual_spectralBottom_mul_norm_sq_le_formEnergy G hG u hFin).trans
      ((ENNReal.toReal_le_of_le_ofReal (by positivity) hE))
  by_contra! h
  obtain ⟨a,ha,hA⟩ := exists_between
    (show (1:ℝ)/2 < Real.sqrt (sInf (realSpectrum (laplacian G hG))) from by
      apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by linarith)]
      norm_num
      exact h)
  have hSq := (sq_lt_sq₀ (show 0 ≤ a by linarith) (Real.sqrt_nonneg _)).mpr hA
  rw [Real.sq_sqrt (by linarith)] at hSq
  exact (not_lt_of_ge (hBound a ha)) hSq

#print axioms quotientRadialTrial_formEnergy_le
#print axioms actual_spectralBottom_mul_norm_sq_le_formEnergy
#print axioms actual_spectralBottom_le_quarter

end WP.V5.Spectral.PattersonSullivan
