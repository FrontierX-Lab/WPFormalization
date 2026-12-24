import Papers.WP.Proof.Volumes.FixedGenusCriticalPositivity
import Papers.WP.Proof.Volumes.PlanarInverse
import Papers.WP.Proof.Analysis.CriticalParameterCoordinates
import Papers.WP.Proof.Intersection.CriticalBackground

/-! The actual fixed-genus finite background expression has an entire numerator.
Its value at the first Bessel critical point is the unique all-degree-two term.
No coefficient asymptotic, fixed-genus estimate, or realization is assumed. -/
noncomputable section
namespace WP.FixedGenus
open Set

lemma background_total_le {N B m : ℕ} (hm : m ≤ B) (l : Fin N → ℕ)
    (hl : l ∈ backgroundVectors N B m) : (∑ i, l i) ≤ m := by
  have hw := (mem_backgroundVectors_iff N B m hm l).mp hl
  calc
    (∑ i, l i) ≤ ∑ i, (i.val+1)*l i := Finset.sum_le_sum (fun i _ => by nlinarith [Nat.zero_le i.val])
    _ = m := hw

lemma background_maximal_unique {N B m : ℕ} (hm : m ≤ B) (l : Fin (N+1) → ℕ)
    (hl : l ∈ backgroundVectors (N+1) B m) (hs : (∑ i, l i) = m) :
    l = Fin.cons m 0 := by
  have hw := (mem_backgroundVectors_iff (N+1) B m hm l).mp hl
  have hsum : (∑ i : Fin (N+1), i.val*l i) = 0 := by
    simp only [Nat.add_mul, one_mul, Finset.sum_add_distrib, hs] at hw
    omega
  have hz (i : Fin N) : l i.succ = 0 := by
    have hle := Finset.single_le_sum (f := fun j : Fin (N+1) => j.val*l j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i.succ)
    rw [hsum] at hle
    have he : (i.val+1)*l i.succ = 0 := Nat.eq_zero_of_le_zero hle
    exact (Nat.mul_eq_zero.mp he).resolve_left (by omega)
  have hh : l 0 = m := by simpa [Fin.sum_univ_succ,hz] using hs
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa using hh
  · simpa using hz j

/-- Clearing only the finite pole in the original shifted background formula. -/
def numerator (P : PsiTheory) (g p : ℕ) (z : ℂ) : ℂ :=
  ∑ l ∈ backgroundVectors (dimension g p+1) (dimension g p+1) (dimension g p),
    (P.psi g (List.replicate p 0 ++ (backgroundDegrees l).map Int.ofNat) : ℂ) *
      (∏ i : Fin (dimension g p+1),
        (-iteratedDeriv (i.val+2) X z)^(l i)/(l i).factorial) *
      (deriv X z)^(dimension g p-∑ i,l i)

lemma numerator_analytic (P : PsiTheory) (g p : ℕ) (z : ℂ) :
    AnalyticAt ℂ (numerator P g p) z := by
  unfold numerator
  apply Finset.analyticAt_fun_sum
  intro l hl
  apply AnalyticAt.mul
  · apply AnalyticAt.mul analyticAt_const
    apply Finset.analyticAt_fun_prod
    intro i hi
    exact (((iteratedDeriv_X_differentiable _).analyticAt z).neg.pow _).div_const
  · exact ((X_differentiable.analyticAt z).deriv).pow _

lemma numerator_critical (P : PsiTheory) (g p : ℕ) :
    numerator P g p (y₀:ℂ) =
      (P.psi g (List.replicate p 0 ++ List.replicate (dimension g p) 2) : ℂ) *
      ((Analysis.criticalB:ℂ)^(dimension g p)/(dimension g p).factorial) := by
  unfold numerator
  rw [derivX_y₀_zero]
  let star : Fin (dimension g p+1) → ℕ := Fin.cons (dimension g p) 0
  have hs : star ∈ backgroundVectors (dimension g p+1) (dimension g p+1) (dimension g p) := by
    apply (mem_backgroundVectors_iff _ _ _ (by omega) _).mpr
    simp [star,Fin.sum_univ_succ]
  rw [Finset.sum_eq_single star]
  · have hX : -iteratedDeriv 2 X (y₀:ℂ) = (Analysis.criticalB:ℂ) := by
      apply Complex.ext
      · simp [Analysis.criticalB]
      · simp [iteratedDeriv_X_im_ofReal]
    simp [star,backgroundDegrees_critical,Fin.sum_univ_succ,Fin.prod_univ_succ,hX]
  · intro l hl hn
    have hle := background_total_le (by omega) l hl
    have hlt : (∑ i,l i) < dimension g p := by
      by_contra h
      exact hn (background_maximal_unique (by omega) l hl (by omega))
    rw [zero_pow (by omega : dimension g p-∑ i,l i ≠ 0),mul_zero]
  · exact fun h => False.elim (h hs)

lemma numerator_ofReal (P : PsiTheory) (g p : ℕ) (hs : Stable g p)
    (Y : ℝ) (ha : a Y ≠ 0) :
    numerator P g p (Y:ℂ) =
      ((a Y^(complexity g p+dimension g p)*shifted P g (List.replicate p 0) Y : ℝ):ℂ) := by
  rw [shifted_zero_fixed_background P g p hs, Finset.mul_sum]
  unfold numerator
  push_cast
  apply Finset.sum_congr rfl
  intro l hl
  have hle := background_total_le (by omega) l hl
  have hj (k : ℕ) : iteratedDeriv k X (Y:ℂ) = ((iteratedDeriv k X (Y:ℂ)).re:ℂ) := by
    apply Complex.ext
    · rfl
    · simp [iteratedDeriv_X_im_ofReal]
  simp_rw [← hj,derivX_ofReal]
  have haC : (a Y:ℂ) ≠ 0 := by exact_mod_cast ha
  have he : complexity g p+dimension g p =
      (dimension g p-∑ i,l i)+(complexity g p+∑ i,l i) := by omega
  rw [he,pow_add]
  field_simp

/-- The actual critical coefficient, not an externally supplied asymptotic constant. -/
def criticalCoefficient (P : PsiTheory) (g p : ℕ) : ℝ :=
  P.psi g (List.replicate p 0 ++ List.replicate (dimension g p) 2) *
    (Analysis.criticalB^(dimension g p)/(dimension g p).factorial)

lemma numerator_critical_eq (P : PsiTheory) (g p : ℕ) :
    numerator P g p (y₀:ℂ) = (criticalCoefficient P g p:ℂ) := by
  rw [numerator_critical]
  push_cast [criticalCoefficient]
  rfl

lemma criticalCoefficient_pos (P : PsiTheory) (g p : ℕ)
    (hs : Stable g p) : 0 < criticalCoefficient P g p :=
  mul_pos (critical_psi_pos P g p hs)
    (div_pos (pow_pos Analysis.criticalB_pos _) (by positivity))

lemma numerator_Phi_real (P : PsiTheory) (g p : ℕ) (hs : Stable g p)
    (x : ℝ) (hx : x ∈ Ico 0 xCritical) :
    numerator P g p (inverseY x:ℂ) =
      (deriv X (inverseY x:ℂ))^(complexity g p+dimension g p) *
        iteratedDeriv p (Phi P g) (x:ℂ) := by
  have hy := inverseY_branch x hx
  rw [numerator_ofReal P g p hs _ (a_pos _ hy.1).ne',derivX_ofReal,
    string_flow_proof P g p hs _ hy.1,hy.2]
  push_cast
  congr 1
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    exact (PositiveConvolution.Phi_iteratedDeriv_real P g p x
      (by simpa only [abs_of_nonneg hx.1] using hx.2)).symm

/-- The meromorphic representation holds on the actual entire cusp disk. -/
lemma numerator_Phi_complex (P : PsiTheory) (g p : ℕ) (hs : Stable g p)
    (z : ℂ) (hz : ‖z‖ < xCritical) :
    numerator P g p (PositiveConvolution.planarInverse P z) =
      (deriv X (PositiveConvolution.planarInverse P z))^(complexity g p+dimension g p) *
        iteratedDeriv p (Phi P g) z := by
  let f : ℂ → ℂ := fun w => numerator P g p (PositiveConvolution.planarInverse P w)
  let h : ℂ → ℂ := fun w =>
      (deriv X (PositiveConvolution.planarInverse P w))^(complexity g p+dimension g p) *
        iteratedDeriv p (Phi P g) w
  have hf : AnalyticOnNhd ℂ f (Metric.ball 0 xCritical) := by
    intro w hw
    apply (numerator_analytic P g p _).comp
    exact PositiveConvolution.planarInverse_analyticAt P w (by simpa using hw)
  have hh : AnalyticOnNhd ℂ h (Metric.ball 0 xCritical) := by
    intro w hw
    have hn : ‖w‖ < xCritical := by simpa using hw
    apply AnalyticAt.mul
    · exact (((X_differentiable.analyticAt _).deriv).comp
        (PositiveConvolution.planarInverse_analyticAt P w hn)).pow _
    · simpa only [iteratedDeriv_eq_iterate] using (Phi_analyticAt_open_disk P g w hn).iterated_deriv p
  have hc : xCritical/2 ∈ Ioo (0:ℝ) xCritical :=
    ⟨half_pos Analysis.xCritical_pos_parameter,half_lt_self Analysis.xCritical_pos_parameter⟩
  have he : EqOn f h (Metric.ball 0 xCritical) := by
    apply Analysis.complex_identity_of_real_germ f h _ (xCritical/2) hf hh
      (convex_ball (0:ℂ) xCritical).isPreconnected
      (by simpa only [Metric.mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos hc.1] using hc.2)
    filter_upwards [isOpen_Ioo.mem_nhds hc] with x hx
    dsimp [f,h]
    rw [PositiveConvolution.planarInverse_ofReal P x ⟨hx.1.le,hx.2⟩]
    exact numerator_Phi_real P g p hs x ⟨hx.1.le,hx.2⟩
  exact he (by simpa using hz)

lemma third_pole_order (g : ℕ) : complexity g 3+dimension g 3 = 5*g+1 := by
  unfold complexity dimension
  omega

lemma third_criticalCoefficient_pos (P : PsiTheory) (g : ℕ) :
    0 < criticalCoefficient P g 3 :=
  criticalCoefficient_pos P g 3 (by unfold Stable;omega)

end WP.FixedGenus
