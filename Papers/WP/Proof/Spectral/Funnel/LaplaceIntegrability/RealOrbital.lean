import Papers.WP.Proof.Spectral.Funnel.LaplaceIntegrability.Cutoff
import Papers.WP.Proof.Spectral.Funnel.PositiveOrbitalMeasure.Measure
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelLaplace
open MeasureTheory Set Real Filter
open WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.FunnelWaistBorel WP.V5.Spectral.FunnelCompact
open WP.V5.Spectral.PrimitiveBlocks
open WP.V5.Spectral.OrientedFunnel WP.V5.Spectral.PositiveOrbital
open WP.Geometry.ActualOrientedPrimitive
open scoped _root_.Topology

def realTerm (f : ℝ→ℝ) (s : Waist) (p : Primitive (actualFunnelGroup s) × ℕ) : ℝ :=
  let x := length (actualFunnelGroup s) p.1
  x*f (((p.2:ℝ)+1)*x)/(2*sinh ((((p.2:ℝ)+1)*x)/2))

theorem realTerm_laplace (a : ℝ) (s : Waist) (p : Primitive (actualFunnelGroup s) × ℕ) :
    realTerm (realLaplace a) s p = actualOrientedDirichletTerm a s p := by
  let x := length (actualFunnelGroup s) p.1
  have hx : 0 < x := length_pos _ p.1
  have hu : 0 < ((p.2:ℝ)+1)*x := mul_pos (by positivity) hx
  let u := ((p.2:ℝ)+1)*x
  have hden : 2*sinh (u/2)=exp (u/2)*(1-exp (-u)) := by
    have he : exp (u/2)*exp (-u)=exp (-(u/2)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [sinh_eq]
    nlinarith
  have hexp : exp (-(a-1/2)*u)=exp (-a*u)*exp (u/2) := by
    rw [← exp_add]
    congr 1
    ring
  have hR : x*exp (-(a-1/2)*u)/(2*sinh (u/2)) =
      x*exp (-a*u)/(1-exp (-u)) := by
    rw [hden,hexp]
    calc
      _ = (exp (u/2)*(x*exp (-a*u)))/(exp (u/2)*(1-exp (-u))) := by ring
      _ = _ := mul_div_mul_left _ _ (exp_ne_zero _)
  change x*exp (-(a-1/2)*|((p.2:ℝ)+1)*x|)/(2*sinh ((((p.2:ℝ)+1)*x)/2)) = _
  rw [abs_of_pos hu]
  dsimp only [actualOrientedDirichletTerm]
  simpa only [Nat.cast_add,Nat.cast_one,x,u] using hR

theorem realTerm_nonneg (f : ℝ→ℝ) (hf : ∀u,0 ≤ f u) (s : Waist)
    (p : Primitive (actualFunnelGroup s) × ℕ) : 0 ≤ realTerm f s p := by
  have hx := length_pos (actualFunnelGroup s) p.1
  exact div_nonneg (mul_nonneg hx.le (hf _)) (mul_nonneg (by norm_num)
    (sinh_nonneg_iff.mpr (by positivity)))

theorem realTerm_le (f g : ℝ→ℝ) (hfg : ∀u,0 < u → f u ≤ g u) (s : Waist)
    (p : Primitive (actualFunnelGroup s) × ℕ) : realTerm f s p ≤ realTerm g s p := by
  have hx := length_pos (actualFunnelGroup s) p.1
  apply div_le_div_of_nonneg_right _ (mul_nonneg (by norm_num) (sinh_nonneg_iff.mpr (by positivity)))
  exact mul_le_mul_of_nonneg_left (hfg _ (mul_pos (by positivity) hx)) hx.le

theorem realTerm_summable (a : ℝ) (ha : 1 < a) (s : Waist)
    (f : ℝ→ℝ) (hf0 : ∀u,0 ≤ f u) (hfa : ∀u,0 < u → f u ≤ realLaplace a u) :
    Summable (realTerm f s) := by
  have hs := (actual_complex_dirichlet_absolutely_convergent s (a:ℂ) ha)
  simp_rw [actual_complex_dirichlet_norm] at hs
  exact hs.of_nonneg_of_le (realTerm_nonneg f hf0 s) (fun p =>
    (realTerm_le f (realLaplace a) hfa s p).trans_eq (realTerm_laplace a s p))

theorem real_orbital_eq_product (a : ℝ) (ha : 1 < a) (s : Waist)
    (f : ℝ→ℝ) (hf0 : ∀u,0 ≤ f u) (hfa : ∀u,0 < u → f u ≤ realLaplace a u) :
    physicalOrientedOrbital f s.val = ∑'p : Primitive (actualFunnelGroup s) × ℕ,realTerm f s p := by
  let _ := WP.V5.Spectral.FunnelPingPongProof.twoParabolicSLGroup_free _
    (WP.V5.Spectral.FunnelPingPongProof.source_waist_parameter_gt_two s.val s.property)
  have hsum := realTerm_summable a ha s f hf0 hfa
  simpa only [physicalOrientedOrbital,dite_eq_left s.property,realTerm] using hsum.tsum_prod.symm

theorem real_laplace_orbital_complex (a : ℝ) (s : ℝ) :
    (physicalOrientedOrbital (realLaplace a) s:ℂ) = complexOrbital (laplaceTest (a:ℂ)) s := by
  by_cases hs : 0 < s
  · rw [← complex_orbital_ofReal]
    dsimp only [complexOrbital]
    rw [dite_eq_left hs,dite_eq_left hs]
    apply tsum_congr
    intro c
    apply tsum_congr
    intro n
    have hu : 0 < ((n:ℝ)+1)*length (actualFunnelGroup ⟨s,hs⟩) c :=
      mul_pos (by positivity) (length_pos _ c)
    dsimp [orientedRepetition,laplaceTest,realLaplace]
    rw [abs_of_pos hu]
    push_cast
    ring
  · dsimp only [physicalOrientedOrbital,complexOrbital]
    rw [dite_eq_right hs,dite_eq_right hs]
    rfl

theorem real_weighted_laplace_integrable (a : ℝ) (ha : 1 < a) :
    IntegrableOn (fun s => waistWeight s*physicalOrientedOrbital (realLaplace a) s) (Ioi 0) := by
  have h := (original_weighted_orbital_integrable (a:ℂ) ha).re
  have he : (fun s => ((waistWeight s:ℂ)*complexOrbital (laplaceTest (a:ℂ)) s).re)=
      (fun s => waistWeight s*physicalOrientedOrbital (realLaplace a) s) := by
    funext s
    rw [← real_laplace_orbital_complex]
    simp only [← Complex.ofReal_mul,Complex.ofReal_re]
  exact he ▸ h

theorem real_orbital_laplace_domination (a : ℝ) (ha : 1 < a) (s : ℝ)
    (f : ℝ→ℝ) (hf0 : ∀u,0 ≤ f u) (hfa : ∀u,0 < u → f u ≤ realLaplace a u) :
    0 ≤ physicalOrientedOrbital f s ∧
      physicalOrientedOrbital f s ≤ physicalOrientedOrbital (realLaplace a) s := by
  refine ⟨physical_oriented_nonneg f hf0 s,?_⟩
  by_cases hs : 0 < s
  · rw [real_orbital_eq_product a ha ⟨s,hs⟩ f hf0 hfa,
      real_orbital_eq_product a ha ⟨s,hs⟩ (realLaplace a) (fun _ => (exp_pos _).le) (fun _ _ => le_rfl)]
    exact (realTerm_summable a ha _ f hf0 hfa).tsum_le_tsum
      (realTerm_le f (realLaplace a) hfa _)
      (realTerm_summable a ha _ (realLaplace a) (fun _ => (exp_pos _).le) (fun _ _ => le_rfl))
  · simp only [physicalOrientedOrbital,dite_eq_right hs,le_refl]
theorem real_orbital_cutoff_tendsto (a : ℝ) (ha : 1 < a) (s : ℝ) :
    Tendsto (fun n => physicalOrientedOrbital (laplaceCutoff a n) s) atTop
      (𝓝 (physicalOrientedOrbital (realLaplace a) s)) := by
  by_cases hs : 0 < s
  · let sw : Waist := ⟨s,hs⟩
    have hsum := (realTerm_summable a ha sw (realLaplace a)
      (fun _ => (exp_pos _).le) (fun _ _ => le_rfl))
    have ht := tendsto_tsum_of_dominated_convergence hsum
      (fun p => by
        change Tendsto (fun n => realTerm (laplaceCutoff a n) sw p) _ _
        unfold realTerm
        exact (tendsto_const_nhds.mul (laplaceCutoff_tendsto a _)).div_const _)
      (Eventually.of_forall (fun n p => by
        rw [Real.norm_eq_abs,abs_of_nonneg (realTerm_nonneg _ (laplaceCutoff_nonneg a n) sw p)]
        exact realTerm_le _ _ (fun u _ => laplaceCutoff_le a n u) sw p))
    have he (n : ℕ) := real_orbital_eq_product a ha sw (laplaceCutoff a n)
      (laplaceCutoff_nonneg a n) (fun u _ => laplaceCutoff_le a n u)
    have hlim := real_orbital_eq_product a ha sw (realLaplace a)
      (fun _ => (exp_pos _).le) (fun _ _ => le_rfl)
    change Tendsto (fun n => ∑'p,realTerm (laplaceCutoff a n) sw p) _
      (𝓝 (∑'p,realTerm (realLaplace a) sw p)) at ht
    rw [hlim]
    exact ht.congr (fun n => (he n).symm)
  · have he (f : ℝ→ℝ) : physicalOrientedOrbital f s=0 := dite_eq_right hs
    simp_rw [he]
    exact tendsto_const_nhds

theorem laplaceCutoff_evenLift (a : ℝ) (n : ℕ) :
    evenLift (laplaceCutoff a n)=laplaceCutoff a n := by
  funext u
  simp only [evenLift,laplaceCutoff,CompactlySupportedContinuousMap.coe_mk,
    ContinuousMap.coe_mk,realLaplace,tent,abs_abs]

theorem orbital_pairing_cutoff_tendsto (a : ℝ) (ha : 1 < a) :
    Tendsto (fun n => orbitalPairing (laplaceCutoff a n)) atTop
      (𝓝 (∫s in Ioi 0,waistWeight s*physicalOrientedOrbital (realLaplace a) s)) := by
  have h := tendsto_integral_of_dominated_convergence
    (fun s => waistWeight s*physicalOrientedOrbital (realLaplace a) s)
    (fun n => ((waistWeight_continuous.measurable).mul
      (real_orbital_measurable (laplaceCutoff a n) (laplaceCutoff a n).continuous.measurable)).aestronglyMeasurable)
    (real_weighted_laplace_integrable a ha)
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hb := real_orbital_laplace_domination a ha s (laplaceCutoff a n)
        (laplaceCutoff_nonneg a n) (fun u _ => laplaceCutoff_le a n u)
      change ‖waistWeight s*physicalOrientedOrbital (laplaceCutoff a n) s‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (waistWeight_nonneg hs.le) hb.1)]
      exact mul_le_mul_of_nonneg_left hb.2 (waistWeight_nonneg hs.le))
    (Eventually.of_forall (fun s => tendsto_const_nhds.mul (real_orbital_cutoff_tendsto a ha s)))
  change Tendsto (fun n => ∫s in Ioi 0,waistWeight s*physicalOrientedOrbital
    (evenLift (laplaceCutoff a n)) s) atTop _
  simpa only [laplaceCutoff_evenLift,Pi.mul_apply] using h
end WP.V5.Spectral.FunnelLaplace
