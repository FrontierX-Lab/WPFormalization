import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.EndpointLogDerivative
import Papers.WP.Proof.Analysis.V5Foundations.ActualRootActionDifferentials
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace WP.V5.DenseGeometry.PositiveGenus
open Set Filter WP.Analysis
open scoped Topology

lemma log_endpoint_differentiable (x : ℝ) (hx : x ∈ Ico (0:ℝ) xCritical) :
    DifferentiableAt ℝ (fun z => Real.log (endpointRho z)) x ∧
    DifferentiableAt ℝ (fun z => Real.log (endpointZ z)) x := by
  have hY := (inverseY_branch x hx).1
  have hinv := inverseY_hasDerivAt_interior x hx
  exact ⟨(((WP.V5.FoundationsDifferentialProof.r_hasDerivAt_physical _ hY).log
      (r_pos _ hY).ne').comp x hinv).differentiableAt,
    ((WP.V5.FoundationsDifferentialProof.logZ_hasDerivAt_physical _ hY).comp x hinv).differentiableAt⟩

lemma log_tilt_variation_of_slope (f : ℝ → ℝ) (x v B : ℝ) (hv : 0 ≤ v)
    (hd : ∀ s ∈ Icc (0:ℝ) v, DifferentiableAt ℝ f (x*Real.exp s))
    (hb : ∀ s ∈ Icc (0:ℝ) v, |(x*Real.exp s)*deriv f (x*Real.exp s)| ≤ B) :
    |f (x*Real.exp v)-f x| ≤ B*v := by
  have hder (s : ℝ) (hs : s ∈ Icc (0:ℝ) v) :
      HasDerivWithinAt (fun s => f (x*Real.exp s))
        (deriv f (x*Real.exp s)*(x*Real.exp s)) (Icc (0:ℝ) v) s :=
    ((hd s hs).hasDerivAt.comp s ((Real.hasDerivAt_exp s).const_mul x)).hasDerivWithinAt
  have hbound (s : ℝ) (hs : s ∈ Icc (0:ℝ) v) :
      ‖deriv f (x*Real.exp s)*(x*Real.exp s)‖ ≤ B := by
    simpa only [Real.norm_eq_abs,mul_comm] using hb s hs
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound (convex_Icc (0:ℝ) v)
    (show (0:ℝ) ∈ Icc (0:ℝ) v from ⟨le_rfl,hv⟩) (show v ∈ Icc (0:ℝ) v from ⟨hv,le_rfl⟩)
  simpa only [Real.exp_zero,mul_one,sub_zero,Real.norm_eq_abs,abs_of_nonneg hv] using h

lemma compact_endpoint_tilt (b : ℝ) (hb : b ∈ Ico (0:ℝ) xCritical) :
    ∃ B D v₀ : ℝ, 0 < B ∧ 0 < D ∧ 0 < v₀ ∧
      (∀ x ∈ Icc (0:ℝ) b, |Real.log (endpointRho x)|+|Real.log (endpointZ x)| ≤ D) ∧
      (∀ x ∈ Ioc (0:ℝ) b, ∀ v ∈ Icc (0:ℝ) v₀,
        x*Real.exp v ∈ Ioo (0:ℝ) xCritical ∧
        |Real.log (endpointRho (x*Real.exp v))-Real.log (endpointRho x)| ≤ B*v ∧
        |Real.log (endpointZ (x*Real.exp v))-Real.log (endpointZ x)| ≤ B*v) := by
  let x₁ : ℝ := (b+xCritical)/2
  have hx₁ : 0<x₁ := by dsimp [x₁];linarith [hb.1,xCritical_pos_parameter]
  have hbx₁ : b<x₁ := by dsimp [x₁];linarith [hb.2]
  have hx₁c : x₁<xCritical := by dsimp [x₁];linarith [hb.2]
  let d : ℝ := max b (x₁/2)
  have hd : 0<d := (half_pos hx₁).trans_le (le_max_right _ _)
  have hd1 : d<x₁ := max_lt hbx₁ (half_lt_self hx₁)
  let v₀ : ℝ := Real.log (x₁/d)
  have hv₀ : 0<v₀ := Real.log_pos ((one_lt_div hd).mpr hd1)
  have hde : d*Real.exp v₀=x₁ := by
    change d*Real.exp (Real.log (x₁/d))=x₁
    rw [Real.exp_log (div_pos hx₁ hd)]
    field_simp
  have harg (x s : ℝ) (hx : x ∈ Ioc (0:ℝ) b) (hs : s ∈ Icc (0:ℝ) v₀) :
      x*Real.exp s ∈ Ioo (0:ℝ) xCritical ∧ x*Real.exp s ≤ x₁ := by
    have hu : x*Real.exp s ≤ d*Real.exp v₀ :=
      mul_le_mul (hx.2.trans (le_max_left _ _)) (Real.exp_le_exp.mpr hs.2)
        (Real.exp_pos _).le hd.le
    rw [hde] at hu
    exact ⟨⟨mul_pos hx.1 (Real.exp_pos _),hu.trans_lt hx₁c⟩,hu⟩
  have hρcont : ContinuousOn (fun x => Real.log (endpointRho x)) (Icc (0:ℝ) b) := by
    intro x hx
    exact (log_endpoint_differentiable x ⟨hx.1,hx.2.trans_lt hb.2⟩).1.continuousAt.continuousWithinAt
  have hZcont : ContinuousOn (fun x => Real.log (endpointZ x)) (Icc (0:ℝ) b) := by
    intro x hx
    exact (log_endpoint_differentiable x ⟨hx.1,hx.2.trans_lt hb.2⟩).2.continuousAt.continuousWithinAt
  obtain ⟨D₁,hD₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hρcont
  obtain ⟨D₂,hD₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hZcont
  let B : ℝ := max ((7/3:ℝ)*Psi x₁) 1
  have hB : 0<B := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨B,max (D₁+D₂) 1,v₀,hB,zero_lt_one.trans_le (le_max_right _ _),hv₀,?_,?_⟩
  · intro x hx
    exact (add_le_add (hD₁ x hx) (hD₂ x hx)).trans (le_max_left _ _)
  · intro x hx v hv
    have hstep (s : ℝ) (hs : s ∈ Icc (0:ℝ) v) :
        x*Real.exp s ∈ Ioo (0:ℝ) xCritical ∧ x*Real.exp s ≤ x₁ :=
      harg x s hx ⟨hs.1,hs.2.trans hv.2⟩
    have hbound (s : ℝ) (hs : s ∈ Icc (0:ℝ) v) :
        |(x*Real.exp s)*deriv (fun z => Real.log (endpointRho z)) (x*Real.exp s)| +
        |(x*Real.exp s)*deriv (fun z => Real.log (endpointZ z)) (x*Real.exp s)| ≤ B := by
      have hh := hstep s hs
      exact (EndpointAux.log_slope_bound _ hh.1).trans
        ((mul_le_mul_of_nonneg_left
          (Psi_strictMonoOn.monotoneOn hh.1 ⟨hx₁,hx₁c⟩ hh.2) (by norm_num : (0:ℝ)≤7/3)).trans
          (le_max_left _ _))
    refine ⟨(harg x v hx hv).1,?_,?_⟩
    · apply log_tilt_variation_of_slope (fun z => Real.log (endpointRho z)) x v B hv.1
      · intro s hs
        exact (log_endpoint_differentiable _ ⟨(hstep s hs).1.1.le,(hstep s hs).1.2⟩).1
      · intro s hs
        have h := hbound s hs
        linarith [abs_nonneg ((x*Real.exp s)*deriv (fun z => Real.log (endpointZ z)) (x*Real.exp s))]
    · apply log_tilt_variation_of_slope (fun z => Real.log (endpointZ z)) x v B hv.1
      · intro s hs
        exact (log_endpoint_differentiable _ ⟨(hstep s hs).1.1.le,(hstep s hs).1.2⟩).2
      · intro s hs
        have h := hbound s hs
        linarith [abs_nonneg ((x*Real.exp s)*deriv (fun z => Real.log (endpointRho z)) (x*Real.exp s))]

end WP.V5.DenseGeometry.PositiveGenus
