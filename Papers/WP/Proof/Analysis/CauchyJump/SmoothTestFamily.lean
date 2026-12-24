module

public import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section
open Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace WP.V5.Task2.CriticalMoving.CauchyJump

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivatives in the real variable of a jointly smooth family retain joint
smoothness in the parameter and the real variable. -/
theorem contDiff_iteratedDeriv_slice (f : P × ℝ → E)
    (hF : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : P × ℝ ↦
      iteratedDeriv n (fun t : ℝ ↦ f (x.1, t)) x.2) := by
  induction n with
  | zero => simpa [iteratedDeriv_zero] using hF
  | succ n ih =>
    let D : P × ℝ → E := fun x ↦ iteratedDeriv n (fun t : ℝ ↦ f (x.1, t)) x.2
    have hD : ContDiff ℝ (⊤ : ℕ∞) D := ih
    have hDiff : ContDiff ℝ (⊤ : ℕ∞) (fun x : P × ℝ ↦ fderiv ℝ D x (0, 1)) :=
      (hD.fderiv_right (by simp)).clm_apply contDiff_const
    suffices hEq : (fun x : P × ℝ ↦ iteratedDeriv (n + 1)
        (fun t : ℝ ↦ f (x.1, t)) x.2) = (fun x ↦ fderiv ℝ D x (0, 1)) by
      rw [hEq]
      exact hDiff
    funext z
    rcases z with ⟨p, x⟩
    have hPath : HasDerivAt (fun t : ℝ ↦ (p, t)) (0, 1) x := by
      exact (hasDerivAt_const x p).prodMk (hasDerivAt_id x)
    have hComp := ((hD.differentiable (by simp) (p, x)).hasFDerivAt.comp_hasDerivAt
      x hPath).deriv
    change deriv (iteratedDeriv n (fun t : ℝ ↦ f (p, t))) x =
      fderiv ℝ D (p, x) (0, 1) at hComp
    rw [iteratedDeriv_succ]
    exact hComp

/-- A jointly smooth family with a fixed compact support is continuous in
the actual smooth-test topology, including all derivative seminorms. -/
theorem continuous_supported_smooth_family [ProperSpace P]
    (f : P × ℝ → E) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (K : Compacts ℝ) (hK : ∀ p : P, tsupport (fun x ↦ f (p, x)) ⊆ K) :
    Continuous (fun p : P ↦
      (⟨fun x ↦ f (p, x), hf.comp (contDiff_const.prodMk contDiff_id),
        fun x hx ↦ image_eq_zero_of_notMem_tsupport (f := fun y : ℝ ↦ f (p, y))
          (fun h ↦ hx (hK p h))⟩ :
        𝓓_{K}(ℝ, E))) := by
  let F (p : P) : 𝓓_{K}(ℝ, E) :=
    ⟨fun x ↦ f (p, x), hf.comp (contDiff_const.prodMk contDiff_id),
      fun x hx ↦ image_eq_zero_of_notMem_tsupport (f := fun y : ℝ ↦ f (p, y))
        (fun h ↦ hx (hK p h))⟩
  apply continuous_iff_continuousAt.mpr
  intro p
  change Tendsto F (𝓝 p) (𝓝 (F p))
  apply (ContDiffMapSupportedIn.withSeminorms ℝ ℝ E ⊤ K).tendsto_nhds F (F p) |>.mpr
  intro n ε hε
  let D : P × ℝ → E := fun x ↦ iteratedDeriv n (fun t ↦ f (x.1, t)) x.2
  have hD : Continuous D := (contDiff_iteratedDeriv_slice f hf n).continuous
  let C : Set (P × ℝ) := Metric.closedBall p 1 ×ˢ (K : Set ℝ)
  have hCc : IsCompact C := (isCompact_closedBall _ _).prod K.isCompact
  have hUnif := hCc.uniformContinuousOn_of_continuous hD.continuousOn
  obtain ⟨δ, hδ, hBound⟩ := Metric.uniformContinuousOn_iff.mp hUnif (ε / 2) (half_pos hε)
  filter_upwards [Metric.ball_mem_nhds p (lt_min one_pos hδ)] with q hq
  have hq₁ := (lt_min_iff.mp (Metric.mem_ball.mp hq)).1
  have hqδ := (lt_min_iff.mp (Metric.mem_ball.mp hq)).2
  refine lt_of_le_of_lt
    ((ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (half_pos hε).le n (F q - F p)).mpr ?_)
    (half_lt_self hε)
  intro x hx
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hnorm : ‖D (q, x) - D (p, x)‖ < ε / 2 := by
    rw [← dist_eq_norm]
    apply hBound (q, x) ⟨Metric.mem_closedBall.mpr hq₁.le, hx⟩
      (p, x) ⟨Metric.mem_closedBall.mpr (by simp), hx⟩
    simpa [Prod.dist_eq, hδ] using hqδ
  have hqD : ContDiffAt ℝ n (F q : ℝ → E) x :=
    ((F q).contDiff.of_le (by simp)).contDiffAt
  have hpD : ContDiffAt ℝ n (F p : ℝ → E) x :=
    ((F p).contDiff.of_le (by simp)).contDiffAt
  have hDiff : iteratedDeriv n (F q - F p : 𝓓_{K}(ℝ, E)) x =
      D (q, x) - D (p, x) := by
    change iteratedDeriv n ((F q : ℝ → E) - (F p : ℝ → E)) x = _
    rw [iteratedDeriv_sub hqD hpD]
    rfl
  rw [hDiff]
  exact hnorm.le

end WP.V5.Task2.CriticalMoving.CauchyJump
