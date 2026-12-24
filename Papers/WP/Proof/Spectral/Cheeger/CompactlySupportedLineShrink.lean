import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A smooth ambient shrink of finitely many radial tracks in an open set. -/

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff Interval

namespace WP.Spectral.RelativeGeodesic

/-- Extend a smooth bounded logarithmic scale for all straight tracks contained in K. -/
theorem exists_compactly_supported_line_shrink
    (K U : Set ℝ) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {D : ℝ} (d : ℝ → ℝ) (hd : ContDiff ℝ (⊤ : ℕ∞) d)
    (hd0 : d 0 = 0) (hD : 0 ≤ D) (hBound : ∀ t, d t ∈ Icc (-D) 0) :
    ∃ (F : ℝ → ℝ ≃ₜ ℝ) (S : Set ℝ),
      F 0 = Homeomorph.refl ℝ ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F p.1 p.2) ∧
      (∀ t, ContDiff ℝ (⊤ : ℕ∞) ((F t).symm : ℝ → ℝ)) ∧
      IsCompact S ∧ S ⊆ U ∧
      (∀ t x, x ∉ S → F t x = x) ∧
      ∀ t x, uIcc x (Real.exp (d t) * x) ⊆ K → F t x = Real.exp (d t) * x := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℝ)
  have hW : IsOpen (U ∩ ball (0 : ℝ) r) := hU.inter isOpen_ball
  obtain ⟨V, hV, hKV, hVU⟩ :=
    hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.2 (subset_inter hKU hr))
  let S := closure V
  have hS : IsCompact S := (isCompact_closedBall (0 : ℝ) r).of_isClosed_subset
    isClosed_closure ((hVU.trans inter_subset_right).trans ball_subset_closedBall)
  have hSU : S ⊆ U := hVU.trans inter_subset_left
  obtain ⟨ψ, hψ, _, hψSupport, hψOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  let B : ℝ → ℝ := fun x => x * ψ x
  have hB : ContDiff ℝ (⊤ : ℕ∞) B := contDiff_id.mul hψ
  have BOne {x : ℝ} (hx : x ∈ K) : B x = x := by
    simp [B, (hψOne x).mp hx]
  have BZero {x : ℝ} (hx : x ∉ S) : B x = 0 := by
    by_contra h
    have hv : x ∈ Function.support ψ := fun hψx => h (by simp [B, hψx])
    rw [hψSupport] at hv
    exact hx (subset_closure hv)
  have hDeriv : Continuous (deriv B) := hB.continuous_deriv (by simp)
  obtain ⟨C₀, hC₀⟩ := (hS.image hDeriv.abs).bddAbove
  let C := max C₀ 0
  have hC : 0 ≤ C := le_max_right _ _
  have hBDeriv (x : ℝ) : |deriv B x| ≤ C := by
    by_cases hx : x ∈ S
    · exact (hC₀ (mem_image_of_mem (fun y => |deriv B y|) hx)).trans (le_max_left _ _)
    · have hEq : B =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_closure.isOpen_compl.mem_nhds hx)] with y hy
        exact BZero hy
      rw [hEq.deriv_eq, deriv_const, abs_zero]
      exact hC
  obtain ⟨m, hm⟩ := exists_nat_gt (D * C + 1)
  have hmR : 0 < (m : ℝ) := lt_trans (by linarith [mul_nonneg hD hC]) hm
  have hmNe : (m : ℝ) ≠ 0 := hmR.ne'
  let a (t : ℝ) := Real.exp (d t / (m : ℝ))
  have ha (t : ℝ) : |a t - 1| ≤ D / (m : ℝ) := by
    have hnonpos : d t / (m : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hBound t).2 hmR.le
    have hle : a t ≤ 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hnonpos
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have hmin := div_le_div_of_nonneg_right (hBound t).1 hmR.le
    rw [neg_div] at hmin
    dsimp [a]
    linarith only [hmin, Real.add_one_le_exp (d t / (m : ℝ))]
  let g : ℝ → ℝ → ℝ := fun t x => x + (a t - 1) * B x
  have gSmooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => g p.1 p.2) := by
    dsimp [g, a, B]
    fun_prop
  have gSmoothSlice (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (g t) :=
    gSmooth.comp (contDiff_const.prodMk contDiff_id)
  have gFix (t x : ℝ) (hx : x ∉ S) : g t x = x := by simp [g, BZero hx]
  have gDerivPositive (t x : ℝ) : 0 < deriv (g t) x := by
    have hBD := (hB.differentiable (by simp) x).hasDerivAt
    have hdg := (hasDerivAt_id x).add (hBD.const_mul (a t - 1))
    have he : deriv (g t) x = 1 + (a t - 1) * deriv B x := hdg.deriv
    have hAbs : |(a t - 1) * deriv B x| < 1 := by
      rw [abs_mul]
      calc
        |a t - 1| * |deriv B x| ≤ (D / (m : ℝ)) * C :=
          mul_le_mul (ha t) (hBDeriv x) (abs_nonneg _) (div_nonneg hD hmR.le)
        _ = D * C / (m : ℝ) := div_mul_eq_mul_div _ _ _
        _ < 1 := (div_lt_one hmR).mpr (by linarith)
    rw [he]
    linarith only [(abs_lt.mp hAbs).1]
  have gSurj (t : ℝ) : Function.Surjective (g t) := by
    intro y
    let R := max (|y| + 1) (r + 1)
    have hR : 0 ≤ R := (abs_nonneg y).trans
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
    have hY : y ∈ Icc (-R) R := abs_le.mp
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
    have hRr : r < R := (lt_add_of_pos_right r zero_lt_one).trans_le (le_max_right _ _)
    have hrS : S ⊆ ball (0 : ℝ) r := hVU.trans inter_subset_right
    have hleft : g t (-R) = -R := gFix t _ (fun h => by
      have hh := mem_ball.mp (hrS h)
      rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_nonneg hR] at hh
      exact hRr.not_ge hh.le)
    have hright : g t R = R := gFix t _ (fun h => by
      have hh := mem_ball.mp (hrS h)
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hR] at hh
      exact hRr.not_ge hh.le)
    apply intermediate_value_univ (-R) R (gSmoothSlice t).continuous
    simpa only [hleft, hright] using hY
  let e (t : ℝ) : ℝ ≃ₜ ℝ :=
    ((strictMono_of_deriv_pos (gDerivPositive t)).orderIsoOfSurjective _ (gSurj t)).toHomeomorph
  have eInv (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) ((e t).symm : ℝ → ℝ) :=
    (e t).contDiff_symm_deriv (fun x => (gDerivPositive t x).ne')
      (fun x => ((gSmoothSlice t).differentiable (by simp) x).hasDerivAt) (gSmoothSlice t)
  let F : ℕ → ℝ → ℝ ≃ₜ ℝ :=
    Nat.rec (fun _ => Homeomorph.refl ℝ) (fun _ step t => (step t).trans (e t))
  have hFSmooth (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => F k p.1 p.2) := by
    induction k with
    | zero => exact contDiff_snd
    | succ k ih => exact gSmooth.comp (contDiff_fst.prodMk ih)
  have hFInv (k : ℕ) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) ((F k t).symm : ℝ → ℝ) := by
    induction k with
    | zero => exact contDiff_id
    | succ k ih => exact ih.comp (eInv t)
  have hFZero (k : ℕ) (x : ℝ) : F k 0 x = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change g 0 (F k 0 x) = x
      simp [g, a, hd0, ih]
  have hFFix (k : ℕ) (t x : ℝ) (hx : x ∉ S) : F k t x = x := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change g t (F k t x) = x
      rw [ih, gFix t x hx]
  refine ⟨F m, S, Homeomorph.ext (hFZero m), hFSmooth m, hFInv m, hS, hSU, hFFix m, ?_⟩
  intro t x hTrack
  let y (k : ℕ) := Real.exp ((k : ℝ) * (d t / (m : ℝ))) * x
  have hPoints (k : ℕ) (hk : k ≤ m) : y k ∈ K := by
    have hkR : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk
    have hneg : d t / (m : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hBound t).2 hmR.le
    have hleft : d t ≤ (k : ℝ) * (d t / (m : ℝ)) := by
      calc
        d t = (m : ℝ) * (d t / (m : ℝ)) := (mul_div_cancel₀ _ hmNe).symm
        _ ≤ _ := mul_le_mul_of_nonpos_right hkR hneg
    have haLower := Real.exp_le_exp.mpr hleft
    have haUpper : Real.exp ((k : ℝ) * (d t / (m : ℝ))) ≤ 1 := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr
        (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) hneg)
    apply hTrack
    by_cases hx : 0 ≤ x
    · have hx' : Real.exp (d t) * x ≤ x := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (haLower.trans haUpper) hx
      rw [uIcc_of_ge hx']
      exact ⟨mul_le_mul_of_nonneg_right haLower hx,
        by simpa only [one_mul] using mul_le_mul_of_nonneg_right haUpper hx⟩
    · have hx' : x ≤ Real.exp (d t) * x := by
        simpa only [one_mul] using
          mul_le_mul_of_nonpos_right (haLower.trans haUpper) (le_of_not_ge hx)
      rw [uIcc_of_le hx']
      exact ⟨by simpa only [one_mul] using
          mul_le_mul_of_nonpos_right haUpper (le_of_not_ge hx),
        mul_le_mul_of_nonpos_right haLower (le_of_not_ge hx)⟩
  have hIterate (k : ℕ) (hk : k ≤ m) : F k t x = y k := by
    induction k with
    | zero => simp [F, y]
    | succ k ih =>
      have hk' : k ≤ m := (Nat.le_succ k).trans hk
      change g t (F k t x) = _
      rw [ih hk']
      dsimp only [g]
      rw [BOne (hPoints k hk')]
      dsimp [y, a]
      rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add]
      ring
  rw [hIterate m le_rfl]
  dsimp [y]
  rw [mul_div_cancel₀ _ hmNe]

end WP.Spectral.RelativeGeodesic
