import Papers.WP.Proof.Analysis.V5NormalizedRadius.LogAmplitudeGerms
import Papers.WP.Proof.Analysis.V5NormalizedRadius.CompactTiltBounds
import Papers.WP.Proof.Analysis.EulerExponentialJets
import Papers.WP.Proof.Analysis.RealAnalyticTrace

/-! A common P-free exponential-tilt disk on every noncritical physical interval.
The three separate real traces are retained before any marking count is chosen. -/
noncomputable section
namespace WP.V5.Stage1.NormalizedRadius
open WP WP.Analysis Set Filter
open scoped Topology

lemma noncritical_shared_radius (b : ℝ) (hb : 0 < b) (hbc : b < xCritical) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x ∈ Ioc (0:ℝ) b,
      ∃ φ U V : ℂ → ℂ,
        AnalyticOnNhd ℂ φ (Metric.closedBall 0 (2*r)) ∧
        AnalyticOnNhd ℂ U (Metric.closedBall 0 (2*r)) ∧
        AnalyticOnNhd ℂ V (Metric.closedBall 0 (2*r)) ∧
        (∀ s : ℝ, |s| ≤ 2*r → x*Real.exp s ∈ Ioo (0:ℝ) xCritical ∧
          φ s=((extractionS (x*Real.exp s)-extractionS x-Psi x*s:ℝ):ℂ) ∧
          U s=((logRPrimitive (x*Real.exp s)-logRPrimitive x:ℝ):ℂ) ∧
          V s=((logQPrimitive (x*Real.exp s)-logQPrimitive x:ℝ):ℂ)) ∧
        ∀ z : ℂ, ‖z‖ ≤ 2*r → ‖φ z‖+‖U z‖+‖V z‖ ≤ C*x := by
  let b₁ : ℝ := (b+xCritical)/2
  have hb₁ : 0 < b₁ := by dsimp [b₁]; linarith [critical_x_pos]
  have hbb₁ : b < b₁ := by dsimp [b₁]; linarith
  have hb₁c : b₁ < xCritical := by dsimp [b₁]; linarith
  obtain ⟨ΩS,hΩS,hcoverS,S,hSa,hSr⟩ := extractionS_common_complex_extension b₁ hb₁ hb₁c
  obtain ⟨ΩB,hΩB,hcoverB,U,V,hUa,hVa,hUVr⟩ := log_primitives_common_complex_extension b₁ hb₁ hb₁c
  let F : ℂ × ℂ → ℂ := fun q => S (q.1*Complex.exp q.2)-S q.1-complexEuler S q.1*q.2
  let G : ℂ × ℂ → ℂ := fun q => U (q.1*Complex.exp q.2)-U q.1
  let H : ℂ × ℂ → ℂ := fun q => V (q.1*Complex.exp q.2)-V q.1
  have hF (x : ℝ) (hx : x ∈ Icc (0:ℝ) b) : AnalyticAt ℂ F ((x:ℂ),0) := by
    have hSx := hSa _ (hcoverS x ⟨hx.1,hx.2.trans hbb₁.le⟩)
    have harg : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1*Complex.exp q.2) ((x:ℂ),0) := analyticAt_fst.mul analyticAt_snd.cexp
    have htilt : AnalyticAt ℂ (fun q : ℂ × ℂ => S (q.1*Complex.exp q.2)) ((x:ℂ),0) :=
      hSx.comp_of_eq harg (by simp)
    exact (htilt.sub (hSx.comp (x := ((x:ℂ),0)) analyticAt_fst)).sub
      (((complexEuler_analyticAt S (x:ℂ) hSx).comp (x := ((x:ℂ),0)) analyticAt_fst).mul analyticAt_snd)
  have hG (x : ℝ) (hx : x ∈ Icc (0:ℝ) b) : AnalyticAt ℂ G ((x:ℂ),0) := by
    have hUx := hUa _ (hcoverB x ⟨hx.1,hx.2.trans hbb₁.le⟩)
    exact (hUx.comp_of_eq (analyticAt_fst.mul analyticAt_snd.cexp : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1*Complex.exp q.2) ((x:ℂ),0))
      (by simp)).sub (hUx.comp (x := ((x:ℂ),0)) analyticAt_fst)
  have hH (x : ℝ) (hx : x ∈ Icc (0:ℝ) b) : AnalyticAt ℂ H ((x:ℂ),0) := by
    have hVx := hVa _ (hcoverB x ⟨hx.1,hx.2.trans hbb₁.le⟩)
    exact (hVx.comp_of_eq (analyticAt_fst.mul analyticAt_snd.cexp : AnalyticAt ℂ (fun q : ℂ × ℂ => q.1*Complex.exp q.2) ((x:ℂ),0))
      (by simp)).sub (hVx.comp (x := ((x:ℂ),0)) analyticAt_fst)
  obtain ⟨rF,CF,hrF,hCF,hFb⟩ := compact_axis_linear_zero_bound b hb.le F hF
    (fun s => by simp [F,complexEuler])
  obtain ⟨rG,CG,hrG,hCG,hGb⟩ := compact_axis_linear_zero_bound b hb.le G hG
    (fun s => by simp [G])
  obtain ⟨rH,CH,hrH,hCH,hHb⟩ := compact_axis_linear_zero_bound b hb.le H hH
    (fun s => by simp [H])
  have hratio : 1 < b₁/b := (one_lt_div hb).mpr hbb₁
  have hlog : 0 < Real.log (b₁/b) := Real.log_pos hratio
  let r : ℝ := min (rF/2) (min (rG/2) (min (rH/2) (Real.log (b₁/b)/4)))
  have hr : 0 < r := by dsimp [r]; positivity
  have h2F : 2*r ≤ rF := by have he := min_le_left (rF/2) (min (rG/2) (min (rH/2) (Real.log (b₁/b)/4))); change r ≤ rF/2 at he; linarith
  have h2G : 2*r ≤ rG := by have he : r ≤ rG/2 := (min_le_right _ _).trans (min_le_left _ _); change r ≤ rG/2 at he; linarith
  have h2H : 2*r ≤ rH := by have he : r ≤ rH/2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)); change r ≤ rH/2 at he; linarith
  have h2log : 2*r ≤ Real.log (b₁/b) := by
    have he : r ≤ Real.log (b₁/b)/4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    change r ≤ Real.log (b₁/b)/4 at he
    linarith
  refine ⟨r,CF+CG+CH,hr,by positivity,?_⟩
  intro x hx
  let φ : ℂ → ℂ := fun s => F ((x:ℂ),s)
  let Ux : ℂ → ℂ := fun s => G ((x:ℂ),s)
  let Vx : ℂ → ℂ := fun s => H ((x:ℂ),s)
  have hxc : x ∈ Icc (0:ℝ) b := ⟨hx.1.le,hx.2⟩
  have hslice (J : ℂ × ℂ → ℂ) (rJ CJ : ℝ)
      (hJ : ∀ x ∈ Icc (0:ℝ) b, ∀ s : ℂ, ‖s‖ ≤ rJ → AnalyticAt ℂ J ((x:ℂ),s) ∧ ‖J ((x:ℂ),s)‖ ≤ CJ*x)
      (hrJ : 2*r ≤ rJ) : AnalyticOnNhd ℂ (fun s : ℂ => J ((x:ℂ),s)) (Metric.closedBall 0 (2*r)) := by
    intro s hs
    have hn : ‖s‖ ≤ 2*r := by simpa only [Metric.mem_closedBall,dist_zero_right] using hs
    exact ((hJ x hxc s (hn.trans hrJ)).1).comp (analyticAt_const.prod analyticAt_id)
  refine ⟨φ,Ux,Vx,hslice F rF CF hFb h2F,hslice G rG CG hGb h2G,hslice H rH CH hHb h2H,?_,?_⟩
  · intro s hs
    have hslog : s ≤ Real.log (b₁/b) := (le_abs_self s).trans (hs.trans h2log)
    have hexp : Real.exp s ≤ b₁/b := by simpa only [Real.exp_log (div_pos hb₁ hb)] using Real.exp_le_exp.mpr hslog
    have htpos : 0 < x*Real.exp s := mul_pos hx.1 (Real.exp_pos _)
    have htupper : x*Real.exp s ≤ b₁ := by
      calc
        _ ≤ b*Real.exp s := mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos _).le
        _ ≤ b*(b₁/b) := mul_le_mul_of_nonneg_left hexp hb.le
        _ = b₁ := by field_simp
    have hxt : x*Real.exp s ∈ Icc (0:ℝ) b₁ := ⟨htpos.le,htupper⟩
    have hx₁ : x ∈ Icc (0:ℝ) b₁ := ⟨hx.1.le,hx.2.trans hbb₁.le⟩
    have htraceS : (fun t : ℝ => S (t:ℂ)) =ᶠ[𝓝 x] (fun t : ℝ => (extractionS t:ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show x ∈ Ioo (0:ℝ) b₁ from ⟨hx.1,hx.2.trans_lt hbb₁⟩)] with t ht
      exact hSr t ⟨ht.1.le,ht.2.le⟩
    have hSx := hSa _ (hcoverS x hx₁)
    have hν := iterated_complexEuler_real_trace S extractionS x hSx
      (analyticAt_real_of_complex_trace S extractionS x hSx htraceS) htraceS 1
    simp only [Function.iterate_one] at hν
    have hν : complexEuler S (x:ℂ)=(WP.Psi x:ℂ) := hν.trans
      (congrArg Complex.ofReal (extractionS_euler_eq_Psi x ⟨hx.1,hx.2.trans_lt hbc⟩))
    refine ⟨⟨htpos,htupper.trans_lt hb₁c⟩,?_,?_,?_⟩
    · dsimp only [φ,F]
      rw [←Complex.ofReal_exp,←Complex.ofReal_mul,hSr _ hxt,hSr _ hx₁,hν]
      push_cast
      ring
    · dsimp only [Ux,G]
      rw [←Complex.ofReal_exp,←Complex.ofReal_mul,(hUVr _ hxt).1,(hUVr _ hx₁).1,Complex.ofReal_sub]
    · dsimp only [Vx,H]
      rw [←Complex.ofReal_exp,←Complex.ofReal_mul,(hUVr _ hxt).2,(hUVr _ hx₁).2,Complex.ofReal_sub]
  · intro z hz
    have hf := (hFb x hxc z (hz.trans h2F)).2
    have hg := (hGb x hxc z (hz.trans h2G)).2
    have hh := (hHb x hxc z (hz.trans h2H)).2
    change ‖F ((x:ℂ),z)‖+‖G ((x:ℂ),z)‖+‖H ((x:ℂ),z)‖ ≤ (CF+CG+CH)*x
    nlinarith only [hf,hg,hh]

end WP.V5.Stage1.NormalizedRadius
