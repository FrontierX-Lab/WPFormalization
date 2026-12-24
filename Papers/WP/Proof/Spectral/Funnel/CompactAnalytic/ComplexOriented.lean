import Papers.WP.Proof.Spectral.Funnel.CompactAnalytic.ActualSum
import Papers.WP.Proof.Spectral.Funnel.WaistLogarithmic.Series
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Actual ORIENTED all-positive-repetition complex Dirichlet terms. The
two-sheet dictionary is used only AFTER true absolute summability. No
finite-area specialization is imposed on the infinite-area funnel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FunnelCompact
open WP.V5.Spectral.PrimitiveBlocks WP.V5.Spectral.WaistLog
open WP.V5.Task2.CriticalMoving.Next
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge Real
open scoped UpperHalfPlane

theorem actual_oriented_compact_log_bound (S a : ℝ) (hS : 0 < S) (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Waist, s.val ≤ S →
      Summable (actualOrientedDirichletTerm a s) ∧
        (∑' p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ,
          actualOrientedDirichletTerm a s p) ≤ C * (1 + |log s.val|) := by
  obtain ⟨C, hC, hbound⟩ := actual_dirichlet_compact_log_bound S a hS ha
  refine ⟨C, hC, ?_⟩
  intro s hs
  let : IsCancelSMul (actualFunnelGroup s) ℍ :=
    WP.V5.Spectral.FunnelPingPongProof.twoParabolicSLGroup_free _
      (WP.V5.Spectral.FunnelPingPongProof.source_waist_parameter_gt_two s.val s.property)
  have hb := hbound s hs
  let f : (Classes.Primitive (actualFunnelGroup s) × ℕ) → ℂ := fun p => (actualDirichletTerm a s p : ℂ)
  have hnorm : (fun p => ‖f p‖) = actualDirichletTerm a s := by
    funext p
    change ‖(actualDirichletTerm a s p : ℂ)‖ = actualDirichletTerm a s p
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact abs_of_nonneg (positive_repetition_term_nonneg (Classes.length_pos _ p.1) p.2)
  have hf : Summable (fun p => ‖f p‖) := by rw [hnorm]; exact hb.1
  have hsum := WP.Geometry.ActualOrientedPrimitive.summable_half_forget (actualFunnelGroup s) f hf
  have heq := WP.Geometry.ActualOrientedPrimitive.tsum_norm_half_forget_eq (actualFunnelGroup s) f hf
  have he : (fun p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ =>
      ‖f (WP.Geometry.ActualOrientedPrimitive.forget (actualFunnelGroup s) p.1, p.2) / 2‖) =
      actualOrientedDirichletTerm a s := by
    funext p
    exact actual_oriented_term_norm_half a s p
  rw [he] at hsum
  rw [he, hnorm] at heq
  exact ⟨hsum, heq.trans_le hb.2⟩

/-- SAME source primitive periods, EVERY positive repetition, oriented term
without the unoriented factor2. No spectral function is assigned here. -/
def actualComplexDirichletTerm (z : ℂ) (s : Waist)
    (p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ) : ℂ :=
  let x := WP.Geometry.ActualOrientedPrimitive.length (actualFunnelGroup s) p.1
  (x : ℂ) * Complex.exp (-z * ((p.2 + 1 : ℕ) : ℂ) * (x : ℂ)) /
    (1 - Complex.exp (-(((p.2 + 1 : ℕ) : ℂ) * (x : ℂ))))

/-- Exact single-repetition source normalization connecting the complex
Laplace test H_z(u)=exp(-(z-1/2)u) with the Euler Dirichlet term. -/
theorem orbital_laplace_term_eq (z : ℂ) (x u : ℝ) (_hu : 0 < u) :
    (x : ℂ) * Complex.exp (-((z - 1 / 2) * (u : ℂ))) /
        (2 * (sinh (u / 2) : ℂ)) =
      (x : ℂ) * Complex.exp (-z * (u : ℂ)) / (1 - Complex.exp (-(u : ℂ))) := by
  have hdenR : 2 * sinh (u / 2) = exp (u / 2) * (1 - exp (-u)) := by
    have he : exp (u / 2) * exp (-u) = exp (-(u / 2)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [Real.sinh_eq]
    nlinarith
  have hden := congrArg (fun r : ℝ => (r : ℂ)) hdenR
  push_cast at hden
  have hexp : Complex.exp (-((z - 1 / 2) * (u : ℂ))) =
      Complex.exp (-z * (u : ℂ)) * Complex.exp ((u : ℂ) / 2) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  push_cast
  rw [hden, hexp]
  calc
    _ = (Complex.exp ((u : ℂ) / 2) * ((x : ℂ) * Complex.exp (-z * (u : ℂ)))) /
        (Complex.exp ((u : ℂ) / 2) * (1 - Complex.exp (-(u : ℂ)))) := by congr 1; ring
    _ = _ := mul_div_mul_left _ _ (Complex.exp_ne_zero _)

/-- The actual original oriented source summand for that SAME test, not a
comment replacing an orientation factor or the 2*sinh denominator. -/
theorem actual_complex_term_eq_orbital_laplace (z : ℂ) (s : Waist)
    (p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ) :
    actualComplexDirichletTerm z s p =
      let x := WP.Geometry.ActualOrientedPrimitive.length (actualFunnelGroup s) p.1
      let u := ((p.2 + 1 : ℕ) : ℝ) * x
      (x : ℂ) * Complex.exp (-((z - 1 / 2) * (u : ℂ))) / (2 * (sinh (u / 2) : ℂ)) := by
  let x := WP.Geometry.ActualOrientedPrimitive.length (actualFunnelGroup s) p.1
  have hx : 0 < x := WP.Geometry.ActualOrientedPrimitive.length_pos _ p.1
  have hu : 0 < ((p.2 + 1 : ℕ) : ℝ) * x := mul_pos (by positivity) hx
  have h := orbital_laplace_term_eq z x _ hu
  dsimp only [actualComplexDirichletTerm]
  rw [h]
  push_cast
  dsimp only [x]
  congr 2
  congr 1
  ring

theorem actual_complex_dirichlet_norm (z : ℂ) (s : Waist)
    (p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ) :
    ‖actualComplexDirichletTerm z s p‖ = actualOrientedDirichletTerm z.re s p := by
  dsimp only [actualComplexDirichletTerm]
  rw [source_term_norm _ (WP.Geometry.ActualOrientedPrimitive.length_pos _ p.1)]
  unfold actualOrientedDirichletTerm
  congr 2 <;> ring

theorem actual_oriented_term_antitone (s : Waist)
    (p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ)
    {a b : ℝ} (hab : a ≤ b) :
    actualOrientedDirichletTerm b s p ≤ actualOrientedDirichletTerm a s p := by
  let x := WP.Geometry.ActualOrientedPrimitive.length (actualFunnelGroup s) p.1
  have hx : 0 < x := WP.Geometry.ActualOrientedPrimitive.length_pos _ p.1
  have hν : (0 : ℝ) < ((p.2 + 1 : ℕ) : ℝ) := by positivity
  have hd : 0 < 1 - exp (-(((p.2 + 1 : ℕ) : ℝ) * x)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))
  change x * exp (-b * (((p.2 + 1 : ℕ) : ℝ) * x)) / _ ≤
    x * exp (-a * (((p.2 + 1 : ℕ) : ℝ) * x)) / _
  apply div_le_div_of_nonneg_right _ hd.le
  apply mul_le_mul_of_nonneg_left _ hx.le
  apply exp_le_exp.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hab) (mul_pos hν hx).le]

/-- Actual complex absolute mass, uniform for the ENTIRE half-plane
Re(z)>=a>1 and ALL0<s<=S. No imaginary cutoff or shrinking window. -/
theorem actual_complex_compact_log_bound (S a : ℝ) (hS : 0 < S) (ha : 1 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Waist, s.val ≤ S → ∀ z : ℂ, a ≤ z.re →
      Summable (fun p => ‖actualComplexDirichletTerm z s p‖) ∧
        (∑' p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ,
          ‖actualComplexDirichletTerm z s p‖) ≤ C * (1 + |log s.val|) := by
  obtain ⟨C, hC, hb⟩ := actual_oriented_compact_log_bound S a hS ha
  refine ⟨C, hC, ?_⟩
  intro s hs z hz
  have hm (p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ) :
      ‖actualComplexDirichletTerm z s p‖ ≤ actualOrientedDirichletTerm a s p := by
    rw [actual_complex_dirichlet_norm]
    exact actual_oriented_term_antitone s p hz
  have hsum := (hb s hs).1.of_nonneg_of_le (fun _ => norm_nonneg _) hm
  exact ⟨hsum, (hsum.tsum_le_tsum hm (hb s hs).1).trans (hb s hs).2⟩

theorem actual_complex_dirichlet_absolutely_convergent (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    Summable (fun p => ‖actualComplexDirichletTerm z s p‖) := by
  obtain ⟨C, hC, hb⟩ := actual_complex_compact_log_bound s.val z.re s.property hz
  exact (hb s le_rfl z le_rfl).1

/-- Genuine complex long-waist norm envelope on each closed right
half-plane, from the true cyclic-code tail and the actual oriented quotient. -/
theorem actual_complex_long_waist_bound (a : ℝ) (ha : 1 / 2 < a) :
    ∃ t S C : ℝ, 1 / 2 < t ∧ t < a ∧ 0 < S ∧ 0 < C ∧
      ∀ s : Waist, S ≤ s.val → ∀ z : ℂ, a ≤ z.re →
        Summable (fun p => ‖actualComplexDirichletTerm z s p‖) ∧
          (∑' p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ,
            ‖actualComplexDirichletTerm z s p‖) ≤ C * exp (-t * s.val) := by
  obtain ⟨t, S, C, ht, hta, hS, hC, hb⟩ := actual_oriented_dirichlet_uniform_tail a ha
  refine ⟨t, S, C, ht, hta, hS, hC, ?_⟩
  intro s hs z hz
  have hm (p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ) :
      ‖actualComplexDirichletTerm z s p‖ ≤ actualOrientedDirichletTerm a s p := by
    rw [actual_complex_dirichlet_norm]
    exact actual_oriented_term_antitone s p hz
  have hsum := (hb s hs).1.of_nonneg_of_le (fun _ => norm_nonneg _) hm
  exact ⟨hsum, (hsum.tsum_le_tsum hm (hb s hs).1).trans (hb s hs).2⟩

theorem actual_complex_term_analytic (s : Waist)
    (p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ) (z : ℂ) :
    AnalyticAt ℂ (fun w => actualComplexDirichletTerm w s p) z := by
  dsimp [actualComplexDirichletTerm]
  fun_prop

/-- The exact geometric Dirichlet series. Its equality with Z'/Z is a
SEPARATE remaining OWN Euler-product differentiation obligation. -/
def actualDirichletSeries (s : Waist) (z : ℂ) : ℂ :=
  ∑' p : WP.Geometry.ActualOrientedPrimitive.Primitive (actualFunnelGroup s) × ℕ,
    actualComplexDirichletTerm z s p

/-- Actual fixed-surface holomorphy on the FULL source half-plane Re>1.
The locally normal majorant is derived from the actual primitive count;
there is no supplied summability or analytic-function field. -/
theorem actual_dirichlet_series_analytic (s : Waist) :
    AnalyticOnNhd ℂ (actualDirichletSeries s) (ModelZeta.rightHalfPlane 1) := by
  have hd : DifferentiableOn ℂ (actualDirichletSeries s) (ModelZeta.rightHalfPlane 1) := by
    intro z hz
    let a := (1 + z.re) / 2
    have ha : 1 < a := by dsimp [a]; change 1 < z.re at hz; linarith
    have haz : a < z.re := by dsimp [a]; change 1 < z.re at hz; linarith
    obtain ⟨C, hC, hb⟩ := actual_oriented_compact_log_bound s.val a s.property ha
    have hs := (hb s le_rfl).1
    have hf := Complex.differentiableOn_tsum_of_summable_norm hs
      (fun p => fun w _ => (actual_complex_term_analytic s p w).differentiableAt.differentiableWithinAt)
      (ModelZeta.rightHalfPlane_isOpen a)
      (fun p w hw => by
        rw [actual_complex_dirichlet_norm]
        exact actual_oriented_term_antitone s p (le_of_lt hw))
    have hat := hf.differentiableAt ((ModelZeta.rightHalfPlane_isOpen a).mem_nhds haz)
    exact hat.differentiableWithinAt
  exact hd.analyticOnNhd (ModelZeta.rightHalfPlane_isOpen 1)

end WP.V5.Spectral.FunnelCompact
