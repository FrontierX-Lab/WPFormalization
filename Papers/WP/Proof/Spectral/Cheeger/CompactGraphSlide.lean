import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose

/-! Compactly supported smooth motions between graphs in the plane. -/

noncomputable section
set_option autoImplicit false

open Metric Set Topology
open scoped ContDiff NNReal Topology

namespace WP.Spectral.RelativeGeodesic

section SmallDisplacement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NontrivialTopology E]

/-- A globally small smooth displacement gives an invertible exact map.
The displacement may be periodic in a collar coordinate. The inverse then
has the same periodicity by injectivity. -/
theorem exists_homeomorph_add_small_smooth_displacement
    (d : E → E) (c : ℝ≥0) (hc : c < 1) (hd : LipschitzWith c d)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) d) :
    ∃ e : E ≃ₜ E, (∀ x, e x = x + d x) ∧ ContDiff ℝ (⊤ : ℕ∞) (e : E → E) ∧
      ContDiff ℝ (⊤ : ℕ∞) (e.symm : E → E) := by
  let I := ContinuousLinearEquiv.refl ℝ E
  let f (x : E) := x + d x
  have hApprox : ApproximatesLinearOn f (I : E →L[ℝ] E) univ c := by
    apply ApproximatesLinearOn.approximatesLinearOn_iff_lipschitzOnWith.mpr
    have hSub : f - ⇑(I : E →L[ℝ] E) = d := by
      funext x
      change x + d x - x = d x
      abel
    rw [hSub]
    exact hd.lipschitzOnWith
  have hI : ‖(I.symm : E →L[ℝ] E)‖₊ = 1 := by
    change ‖ContinuousLinearMap.id ℝ E‖₊ = 1
    exact ContinuousLinearMap.nnnorm_id
  let e := hApprox.toHomeomorph f (f' := I) (Or.inr (by rw [hI, inv_one]; exact hc))
  have hMap : (e : E → E) = f := rfl
  have hCont : ContDiff ℝ (⊤ : ℕ∞) (e : E → E) := by
    rw [hMap]
    exact contDiff_id.add hsmooth
  have hUnit (x : E) : IsUnit (1 + fderiv ℝ d x) := by
    have hBound : ‖-fderiv ℝ d x‖ < 1 := by
      rw [norm_neg]
      exact (norm_fderiv_le_of_lipschitz ℝ hd).trans_lt (by simpa using NNReal.coe_lt_coe.mpr hc)
    simpa only [sub_neg_eq_add] using IsUnit.one_sub_of_norm_lt_one hBound
  choose u hu using hUnit
  let df (x : E) : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit (u x)
  have hDeriv (x : E) : HasFDerivAt (e : E → E) (df x : E →L[ℝ] E) x := by
    rw [hMap]
    have hdf : (df x : E →L[ℝ] E) = 1 + fderiv ℝ d x := hu x
    rw [hdf]
    exact (hasFDerivAt_id x).add (hsmooth.differentiable (by simp) x).hasFDerivAt
  exact ⟨e, fun x => congrFun hMap x, hCont, e.contDiff_symm hDeriv hCont⟩

end SmallDisplacement

/-- The full compact vertical track between two graphs over a closed interval. -/
def graphSlideTrack (a b : ℝ) (f g : ℝ → ℝ) : Set (ℝ × ℝ) :=
  (fun p : ℝ × ℝ => (p.1, f p.1 + p.2 * (g p.1 - f p.1))) '' (Icc a b ×ˢ Icc 0 1)

/-- Move two smooth graphs which agree outside a compact horizontal
interval. The ambient support is compactly contained in any prescribed
open neighborhood of all the vertical tracks. -/
theorem exists_supported_smooth_graphSlide {a b : ℝ} (f g : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hAgree : EqOn f g (Ioo a b)ᶜ)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (hInside : graphSlideTrack a b f g ⊆ U) :
    ∃ (A : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (S : Set (ℝ × ℝ)),
      A 0 = Homeomorph.refl _ ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => A p.1 p.2) ∧
      (∀ t, ContDiff ℝ ∞ ((A t).symm : ℝ × ℝ → ℝ × ℝ)) ∧
      IsCompact S ∧ S ⊆ U ∧ (∀ t p, p ∉ S → A t p = p) ∧
      ∀ t x, A t (x, f x) = (x, f x + Real.smoothTransition t * (g x - f x)) := by
  let K := graphSlideTrack a b f g
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image
    (continuous_fst.prodMk ((hf.continuous.comp continuous_fst).add
      (continuous_snd.mul ((hg.sub hf).continuous.comp continuous_fst))))
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℝ × ℝ)
  have hW : IsOpen (U ∩ ball (0 : ℝ × ℝ) r) := hU.inter isOpen_ball
  obtain ⟨V, hV, hKV, hVU⟩ :=
    hK.exists_isOpen_closure_subset (hW.mem_nhdsSet.2 (subset_inter hInside hr))
  let S := closure V
  have hS : IsCompact S := (isCompact_closedBall (0 : ℝ × ℝ) r).of_isClosed_subset
    isClosed_closure ((hVU.trans inter_subset_right).trans ball_subset_closedBall)
  have hSU : S ⊆ U := hVU.trans inter_subset_left
  obtain ⟨ψ, hψ, _, hψSupport, hψOne⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  let D (p : ℝ × ℝ) : ℝ × ℝ := (0, (g p.1 - f p.1) * ψ p)
  have hD : ContDiff ℝ ∞ D := contDiff_const.prodMk (((hg.sub hf).comp contDiff_fst).mul hψ)
  have hDZero (p : ℝ × ℝ) (hp : p ∉ S) : D p = 0 := by
    have hψZero : ψ p = 0 := by
      by_contra h
      have hMem : p ∈ Function.support ψ := h
      exact hp (subset_closure (hψSupport ▸ hMem))
    simp [D, hψZero]
  have hCompact : HasCompactSupport D := HasCompactSupport.intro hS hDZero
  obtain ⟨M, hMLip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hCompact hD (by simp)
  obtain ⟨m, hm⟩ := exists_nat_gt (M : ℝ)
  have hmPos : 0 < (m : ℝ) := lt_of_le_of_lt M.coe_nonneg hm
  let C : ℝ≥0 := M / (m : ℝ≥0)
  have hC : C < 1 := by
    apply NNReal.coe_lt_coe.mp
    simpa [C] using (div_lt_one hmPos).mpr hm
  let σ (t : ℝ) := Real.smoothTransition t / (m : ℝ)
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff.div_const _
  have hScaledLip (t : ℝ) : LipschitzWith C (fun p => σ t • D p) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hNorm : ‖σ t‖ ≤ 1 / (m : ℝ) := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.smoothTransition.nonneg t) hmPos.le)]
      exact div_le_div_of_nonneg_right (Real.smoothTransition.le_one t) hmPos.le
    rw [dist_smul₀]
    calc
      ‖σ t‖ * dist (D x) (D y) ≤ (1 / (m : ℝ)) * ((M : ℝ) * dist x y) :=
        mul_le_mul hNorm (hMLip.dist_le_mul x y) dist_nonneg (by positivity)
      _ = (C : ℝ) * dist x y := by simp [C, div_eq_mul_inv, mul_assoc, mul_comm]
  choose step hStep _hStepSmooth hStepInv using
    fun t : ℝ => exists_homeomorph_add_small_smooth_displacement
      (fun p => σ t • D p) C hC (hScaledLip t)
      ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => σ t)).smul hD)
  have hStepJoint : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => step p.1 p.2) := by
    have hWritten : (fun p : ℝ × (ℝ × ℝ) => step p.1 p.2) =
        fun p => p.2 + σ p.1 • D p.2 := funext (fun p => hStep p.1 p.2)
    rw [hWritten]
    have htime : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => σ p.1) := hσ.comp contDiff_fst
    have hspace : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => D p.2) := hD.comp contDiff_snd
    exact contDiff_snd.add (htime.smul hspace)
  let A : ℕ → ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    Nat.rec (fun _ => Homeomorph.refl _) (fun _ prev t => (prev t).trans (step t))
  have hASmooth (n : ℕ) : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => A n p.1 p.2) := by
    induction n with
    | zero => exact contDiff_snd
    | succ n ih => exact hStepJoint.comp (contDiff_fst.prodMk ih)
  have hAInv (n : ℕ) (t : ℝ) : ContDiff ℝ ∞ ((A n t).symm : ℝ × ℝ → ℝ × ℝ) := by
    induction n with
    | zero => exact contDiff_id
    | succ n ih => exact ih.comp (hStepInv t)
  have hAFix (n : ℕ) (t : ℝ) (p : ℝ × ℝ) (h : σ t • D p = 0) : A n t p = p := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step t (A n t p) = p
      rw [ih, hStep, h, add_zero]
  refine ⟨A m, S, Homeomorph.ext (fun p => hAFix m 0 p (by simp [σ])),
    hASmooth m, hAInv m, hS, hSU, fun t p h => hAFix m t p (by rw [hDZero p h, smul_zero]), ?_⟩
  intro t x
  by_cases hx : x ∈ Icc a b
  · have hBetween (n : ℕ) (hn : n ≤ m) :
        (x, f x + (n : ℝ) * (σ t * (g x - f x))) ∈ K := by
      let u := (n : ℝ) / (m : ℝ) * Real.smoothTransition t
      have hu : 0 ≤ u := mul_nonneg (div_nonneg (Nat.cast_nonneg _) hmPos.le)
        (Real.smoothTransition.nonneg t)
      have hRatio : (n : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmPos).mpr (by exact_mod_cast hn)
      have hu' : u ≤ 1 := calc
        u ≤ 1 * Real.smoothTransition t :=
          mul_le_mul_of_nonneg_right hRatio (Real.smoothTransition.nonneg t)
        _ ≤ 1 := by simpa only [one_mul] using Real.smoothTransition.le_one t
      refine ⟨(x, u), ⟨hx, ⟨hu, hu'⟩⟩, ?_⟩
      apply Prod.ext
      · rfl
      · dsimp [u, σ]
        ring
    have hGraph (n : ℕ) (hn : n ≤ m) :
        A n t (x, f x) = (x, f x + (n : ℝ) * (σ t * (g x - f x))) := by
      induction n with
      | zero => simp [A]
      | succ n ih =>
        have hn' := (Nat.le_succ n).trans hn
        change step t (A n t (x, f x)) = _
        rw [ih hn', hStep]
        apply Prod.ext
        · change x + σ t * 0 = x
          rw [mul_zero, add_zero]
        · change f x + (n : ℝ) * (σ t * (g x - f x)) +
            σ t * ((g x - f x) * ψ (x, f x + (n : ℝ) * (σ t * (g x - f x)))) =
            f x + (n.succ : ℝ) * (σ t * (g x - f x))
          rw [(hψOne _).mp (hBetween n hn'), mul_one, Nat.cast_succ]
          ring
    rw [hGraph m le_rfl]
    apply Prod.ext
    · rfl
    · dsimp [σ]
      field_simp [hmPos.ne']
  · have hx' : x ∉ Ioo a b := fun h => hx (Ioo_subset_Icc_self h)
    have hZero : D (x, f x) = 0 := by simp [D, hAgree hx']
    rw [hAFix m t (x, f x) (by rw [hZero, smul_zero])]
    simp [hAgree hx']

end WP.Spectral.RelativeGeodesic
