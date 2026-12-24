import Papers.WP.Proof.Spectral.Huang.ModelDistribution.Comparison
import Papers.WP.Proof.Spectral.Huang.ModelDistribution.CutoffComplete
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-! OWN analytic continuation of the genuine difference. The two open
half-planes are joined to real infinity without crossing the closed support. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelDistribution
open MeasureTheory Set Complex Filter TopologicalSpace CriticalCountProof
open WP.V5.Task2.CriticalMoving ActualResolvent CauchyCutoff
open scoped _root_.Topology Distributions

lemma cauchy_continuation_signed (a q m e : ℝ) (he : e ≠ 0) (B D : ℂ → ℂ)
    (hB : DifferentiableOn ℂ B (Complex.ofReal '' Icc (0 : ℝ) a)ᶜ)
    (hD : AnalyticOnNhd ℂ D {z : ℂ | q < ‖z‖})
    (hreal : ∀ v : ℝ, m < v → B (v : ℂ)=D (v : ℂ)) :
    ∀ z : ℂ, q < z.re → 0 < e*z.im → B z=D z := by
  let V : Set ℂ := {z : ℂ | q < z.re ∧ 0 < e*z.im}
  let R : Set ℂ := {z : ℂ | max q a < z.re}
  let U : Set ℂ := V ∪ R
  have hV : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im))
  have hR : IsOpen R := isOpen_lt continuous_const Complex.continuous_re
  have hU : IsOpen U := hV.union hR
  have hcV : Convex ℝ V := by
    intro x hx y hy α β hα hβ hab
    have hre := convex_Ioi q hx.1 hy.1 hα hβ hab
    have him := convex_Ioi (0 : ℝ) hx.2 hy.2 hα hβ hab
    change q < (α • x + β • y).re ∧ 0 < e*(α • x + β • y).im
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    constructor
    · exact hre
    · have hi : e*(α*x.im+β*y.im)=α*(e*x.im)+β*(e*y.im) := by ring
      rw [hi]
      exact him
  have hcR : Convex ℝ R := convex_halfSpace_re_gt (max q a)
  let v0 : ℝ := max (max q a) m+1
  have hvR : max q a < v0 := by dsimp [v0]; linarith [le_max_left (max q a) m]
  have hvm : m < v0 := by dsimp [v0]; linarith [le_max_right (max q a) m]
  have hconn : IsPreconnected U := by
    apply hcV.isPreconnected.union' _ hcR.isPreconnected
    refine ⟨(v0 : ℂ)+(e : ℂ)*Complex.I, ?_, ?_⟩
    · change q < ((v0 : ℂ)+(e : ℂ)*Complex.I).re ∧ 0 < e*((v0 : ℂ)+(e : ℂ)*Complex.I).im
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, mul_zero, Complex.I_im, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, mul_one, zero_add]
      exact ⟨lt_of_le_of_lt (le_max_left q a) hvR, mul_self_pos.mpr he⟩
    · change max q a < ((v0 : ℂ)+(e : ℂ)*Complex.I).re
      simpa using hvR
  have hoff : U ⊆ (Complex.ofReal '' Icc (0 : ℝ) a)ᶜ := by
    intro z hz
    rintro ⟨x,hx,rfl⟩
    rcases hz with hz | hz
    · change q < (x : ℂ).re ∧ 0 < e*(x : ℂ).im at hz
      simp only [Complex.ofReal_im, mul_zero, lt_self_iff_false, and_false] at hz
    · change max q a < (x : ℂ).re at hz
      simp only [Complex.ofReal_re] at hz
      linarith [le_max_right q a, hx.2]
  have hext : U ⊆ {z : ℂ | q < ‖z‖} := by
    intro z hz
    have hr : q < z.re := by
      rcases hz with hz | hz
      · exact hz.1
      · exact (le_max_left q a).trans_lt hz
    exact hr.trans_le (Complex.re_le_norm z)
  have hBa : AnalyticOnNhd ℂ B U := (hB.mono hoff).analyticOnNhd hU
  have hDa : AnalyticOnNhd ℂ D U := hD.mono hext
  have hb : (v0 : ℂ) ∈ U := Or.inr hvR
  have hacc : (v0 : ℂ) ∈ closure ({z : ℂ | B z=D z} \ {(v0 : ℂ)}) := by
    let seq : ℕ → ℂ := fun n => ((v0+1/((n : ℝ)+1) : ℝ) : ℂ)
    have ht : Tendsto seq atTop (𝓝 (v0 : ℂ)) := by
      have h := Complex.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := v0)).add tendsto_one_div_add_atTop_nhds_zero_nat)
      simpa only [seq,Function.comp_def,add_zero] using h
    apply mem_closure_of_tendsto ht (Eventually.of_forall ?_)
    intro n
    have hn : 0 < 1/((n : ℝ)+1) := by positivity
    refine ⟨hreal _ (by linarith), ?_⟩
    change seq n ≠ (v0 : ℂ)
    intro heq
    have hh := congrArg Complex.re heq
    simp only [seq,Complex.ofReal_re] at hh
    linarith
  intro z hz him
  exact hBa.eqOn_of_preconnected_of_mem_closure hDa hconn hb hacc (Or.inl ⟨hz,him⟩)

lemma cauchy_continuation_off_real (a q m : ℝ) (B D : ℂ → ℂ)
    (hB : DifferentiableOn ℂ B (Complex.ofReal '' Icc (0 : ℝ) a)ᶜ)
    (hD : AnalyticOnNhd ℂ D {z : ℂ | q < ‖z‖})
    (hreal : ∀ v : ℝ, m < v → B (v : ℂ)=D (v : ℂ)) :
    ∀ z : ℂ, q < z.re → z.im ≠ 0 → B z=D z := by
  intro z hz him
  rcases lt_or_gt_of_ne him with hi | hi
  · exact cauchy_continuation_signed a q m (-1) (by norm_num) B D hB hD hreal z hz (by linarith)
  · exact cauchy_continuation_signed a q m 1 one_ne_zero B D hB hD hreal z hz (by simpa)

open WP WP.External CriticalMeanSource IntegratedAnalytic ShiftedFourier ModelZeta FiniteCauchy
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Task2.CriticalMoving.Next
universe u v w

/-- The ACTUAL weighted second distribution and the finite physical model
agree on every test above q>1. The cutoff is internally chosen so the FULL
remaining physical model tail lies below q. Endpoint derivatives at a remain
inside the comparison, rather than being removed from its domain. -/
theorem source_actual_weighted_distribution_above_one {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource Bsrc)
    (Dsrc : ClassicalBorderedWPSource W A.bordered) (F : SchulzeExact.NormalSourceFamily)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
    (b : HuangBump) (E : ActualWeightedExtension G H A b) (q : ℝ) (hq : 1 < q) :
    ∃ (T : ComplexDistribution) (S : ℝ),
      (∀ phi : RealTest, T phi = ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ)) ∧
      0 < S ∧ (∀ s : ℝ, S ≤ s → modelPoint b s < q) ∧
      ∀ phi : RealTest, tsupport phi ⊆ Ioi q → T phi=finiteModelDistribution b S phi := by
  obtain ⟨Smin,_hSmin,hmodelTail⟩ := model_tail_below b q hq
  obtain ⟨T,C,a,sigma0,S,R,hT,hs,hC,_han,_ha,_ha0,_h01,hSmin,hS,_hR,hD,hDiff⟩ :=
    exists_actual_cauchy_model_difference_beyond G H A Bsrc W Dsrc F BG J PC Z hZ b E q hq Smin
  obtain ⟨Bc,_hBc,hBc,hvan,hReal⟩ := finite_model_difference_cauchy b S T C hC hs
  let m : ℝ := max (sourceMultiplierF b (2 : ℂ)).re (huangMultiplierA b)
  have hreal : ∀ v : ℝ, m < v → Bc (v : ℂ)=contourRemainder b Z S a sigma0 R (v : ℂ) := by
    intro v hv
    have hvF : (sourceMultiplierF b (2 : ℂ)).re < v := (le_max_left _ _).trans_lt hv
    have hva : huangMultiplierA b < v := (le_max_right _ _).trans_lt hv
    rw [hReal v hva]
    convert hDiff v hvF using 2
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s _hs
    dsimp only
    have he : sourceMultiplierF b (modelExponent s : ℂ)=(modelPoint b s : ℂ) :=
      (actual_source_multiplier_vertical_bound b (modelExponent s)).2.1
    rw [he]
  have hOutside : DifferentiableOn ℂ Bc (Complex.ofReal '' Icc (0 : ℝ) (huangMultiplierA b))ᶜ := by
    apply hBc.mono
    intro z hz hzs
    apply hz
    obtain ⟨x,hx,hxeq⟩ := hzs
    exact ⟨x,finite_model_difference_support b S T hs hx,hxeq⟩
  have hEq := cauchy_continuation_off_real (huangMultiplierA b) q m Bc
    (contourRemainder b Z S a sigma0 R) hOutside hD hreal
  have hOpen : IsOpen {z : ℂ | q < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hHol : DifferentiableOn ℂ (contourRemainder b Z S a sigma0 R) {z : ℂ | q < z.re} :=
    hD.differentiableOn.mono (fun z hz => hz.trans_le (Complex.re_le_norm z))
  have hz := hvan {z : ℂ | q < z.re} hOpen
    ⟨contourRemainder b Z S a sigma0 R,hHol,fun z hz him => (hEq z hz him).symm⟩
  refine ⟨T,S,hT,hS,fun s hsS => hmodelTail s (hSmin.trans hsS),?_⟩
  intro phi hphi
  have hzero := hz phi (by
    intro x hx
    change q < (x : ℂ).re
    exact hphi hx)
  change (T-finiteModelDistribution b S) phi=0 at hzero
  rw [sub_apply] at hzero
  exact sub_eq_zero.mp hzero

end WP.V5.Spectral.ModelDistribution
