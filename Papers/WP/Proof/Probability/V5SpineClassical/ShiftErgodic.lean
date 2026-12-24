import Papers.WP.Proof.Probability.V5SpineClassical.StationaryTrajectory
import Papers.WP.Proof.Probability.V5SpineClassical.Poisson

/-! The invariant events of the original stationary Markov trajectory have
probability zero or one under a finite-step Doeblin minorization. -/

noncomputable section

set_option maxHeartbeats 600000

open MeasureTheory ProbabilityTheory Set Preorder Filter
open scoped ENNReal

namespace WP.Probability.SpineClassical

open SpineClassicalProposal

private theorem kernel_comp_dirac {E Y : Type} [MeasurableSpace E] [MeasurableSpace Y]
    (K : Kernel E Y) (x : E) :
    K ∘ₘ Measure.dirac x = K x :=
  Measure.dirac_bind K.measurable x

private theorem homogeneousTrajectory_on_dirac {E : Type} [MeasurableSpace E]
    (K : Kernel E E) [IsMarkovKernel K] (x : E) :
    Kernel.trajMeasure (X := fun _ => E) (Measure.dirac x) (stationaryHistoryKernel K) =
      homogeneousTrajectory K x := by
  rw [Kernel.trajMeasure, Measure.map_dirac' (MeasurableEquiv.piUnique _).symm.measurable,
    kernel_comp_dirac]
  rfl

private theorem homogeneousTrajectory_map_tail {E : Type} [MeasurableSpace E]
    (K : Kernel E E) [IsMarkovKernel K] (n : ℕ) (x : E) :
    (homogeneousTrajectory K x).map (trajectoryTail n) =
      homogeneousTrajectory K ∘ₘ (K^n) x := by
  rw [← homogeneousTrajectory_on_dirac K x, trajMeasure_map_trajectoryTail, kernel_comp_dirac]
  unfold Kernel.trajMeasure homogeneousTrajectory
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
  rfl

private theorem invariant_kernel_power {E : Type} [MeasurableSpace E]
    (ν : Measure E) (K : Kernel E E) (hK : K.Invariant ν) (n : ℕ) :
    (K^n : Kernel E E).Invariant ν := by
  induction n with
  | zero =>
    change (K^0 : Kernel E E) ∘ₘ ν = ν
    rw [pow_zero, show (1 : Kernel E E) = Kernel.id from rfl, Measure.id_comp]
  | succ n ih =>
    change (K^(n+1) : Kernel E E) ∘ₘ ν = ν
    rw [pow_succ']
    change (K ∘ₖ (K^n : Kernel E E)) ∘ₘ ν = ν
    rw [← Measure.comp_assoc, ih.def, hK.def]

private theorem markov_kernel_power {E : Type} [MeasurableSpace E]
    (K : Kernel E E) [IsMarkovKernel K] (n : ℕ) : IsMarkovKernel (K^n : Kernel E E) := by
  induction n with
  | zero =>
    rw [pow_zero]
    change IsMarkovKernel (Kernel.id : Kernel E E)
    infer_instance
  | succ n ih =>
    rw [pow_succ']
    change IsMarkovKernel (K ∘ₖ (K^n : Kernel E E))
    let _ : IsMarkovKernel (K^n : Kernel E E) := ih
    infer_instance

private theorem trajectoryTail_preimage_of_shift_preimage {E : Type}
    {s : Set (ℕ → E)} (hs : leftShift ⁻¹' s = s) (n : ℕ) :
    trajectoryTail n ⁻¹' s = s := by
  induction n with
  | zero =>
    have hZero : (trajectoryTail 0 : (ℕ → E) → (ℕ → E)) = id := by
      funext x k
      simp [trajectoryTail]
    rw [hZero, Set.preimage_id]
  | succ n ih =>
    have hComp : (trajectoryTail (n+1) : (ℕ → E) → (ℕ → E)) = leftShift ∘ trajectoryTail n := by
      funext x k
      show x (n+1+k) = x (n+(k+1))
      congr 1
      omega
    rw [hComp, Set.preimage_comp, hs, ih]

/-- The original stationary Ionescu–Tulcea shift is ergodic on its
literal full trajectories under the original finite-step minorization. -/
theorem classical_doeblin_shift_ergodic : DoeblinShiftErgodicTarget := by
  intro E _ _ ν K _ _ hK m _hm ε hε hε₁ hMinor
  let κ := stationaryHistoryKernel K
  let P := Kernel.trajMeasure (X := fun _ => E) ν κ
  refine ⟨stationary_trajMeasure_shift_preserving K ν hK, ⟨?_⟩⟩
  intro s hS hInvariant
  let H := homogeneousTrajectory K
  let q (x : E) := H x s
  let f (x : E) := (q x).toReal
  have hq : Measurable q := Kernel.measurable_coe H hS
  have hqBound (x : E) : q x ≤ 1 := prob_le_one
  have hqFinite (x : E) : q x < ∞ := (hqBound x).trans_lt ENNReal.one_lt_top
  have hf : Measurable f := hq.ennreal_toReal
  have hfBound (x : E) : |f x| ≤ 1 := by
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (hqBound x)).trans_eq ENNReal.toReal_one
  have hfHarmonic (x : E) : (∫ z, f z ∂(K^m) x) = f x := by
    have h := congrArg (fun η : Measure (ℕ → E) => η s) (homogeneousTrajectory_map_tail K m x)
    rw [Measure.map_apply (measurable_trajectoryTail m) hS,
      trajectoryTail_preimage_of_shift_preimage hInvariant m,
      Measure.bind_apply hS (Kernel.aemeasurable H)] at h
    change q x = ∫⁻ z, q z ∂(K^m) x at h
    rw [show (∫ z, f z ∂(K^m) x) = _ from
      integral_toReal hq.aemeasurable (ae_of_all _ hqFinite)]
    exact congrArg ENNReal.toReal h.symm
  have hMinorHalf (x : E) : ENNReal.ofReal (ε/2) • ν ≤ (K^m) x := by
    apply le_trans _ (hMinor x)
    have h : ENNReal.ofReal (ε/2) ≤ ENNReal.ofReal ε :=
      ENNReal.ofReal_le_ofReal (by linarith)
    gcongr
  let _ : IsMarkovKernel (K^m : Kernel E E) := markov_kernel_power K m
  have hValues := stationary_doeblin_harmonic_constant ν (K^m)
    (invariant_kernel_power ν K hK m) (ε/2) (by linarith) (by linarith)
    hMinorHalf f hf hfBound hfHarmonic
  let c := ENNReal.ofReal (∫ z, f z ∂ν)
  have hConst (x : E) : q x = c := by
    rw [← ENNReal.ofReal_toReal (hqFinite x).ne]
    exact congrArg ENNReal.ofReal (hValues x)
  have hIndependent : P.restrict s = c • P := by
    apply trajectory_measure_ext_by_prefix
    intro n
    ext A hA
    let map (ω : ℕ → E) := (Preorder.frestrictLe n ω, trajectoryTail n ω)
    have hMap : Measurable map := (measurable_frestrictLe n).prodMk (measurable_trajectoryTail n)
    have hSet : map ⁻¹' (A ×ˢ s) = Preorder.frestrictLe n ⁻¹' A ∩ s := by
      ext ω
      have hTail : trajectoryTail n ω ∈ s ↔ ω ∈ s := by
        change ω ∈ trajectoryTail n ⁻¹' s ↔ ω ∈ s
        rw [trajectoryTail_preimage_of_shift_preimage hInvariant n]
      change (Preorder.frestrictLe n ω ∈ A ∧ trajectoryTail n ω ∈ s) ↔ _
      simpa only [Set.mem_inter_iff, Set.mem_preimage] using and_congr_right (fun _ => hTail)
    have hJoint := congrArg (fun μ : Measure ((Finset.Iic n → E) × (ℕ → E)) => μ (A ×ˢ s))
      (trajMeasure_map_history_tail K ν n)
    change (P.map map) (A ×ˢ s) = _ at hJoint
    rw [Measure.map_apply hMap (hA.prod hS), hSet, Measure.compProd_apply_prod hA hS] at hJoint
    change P (Preorder.frestrictLe n ⁻¹' A ∩ s) =
      ∫⁻ p in A, q (historyEndState n p) ∂P.map (Preorder.frestrictLe n) at hJoint
    simp_rw [hConst] at hJoint
    rw [lintegral_const, Measure.restrict_apply_univ,
      Measure.map_apply (measurable_frestrictLe n) hA] at hJoint
    rw [Measure.map_apply (measurable_frestrictLe n) hA,
      Measure.map_apply (measurable_frestrictLe n) hA,
      Measure.restrict_apply ((measurable_frestrictLe n) hA), Measure.smul_apply, smul_eq_mul]
    exact hJoint
  have hMass : P s = c := by
    simpa [Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] using
      congrArg (fun μ : Measure (ℕ → E) => μ Set.univ) hIndependent
  have hSelf : P s = P s * P s := by
    have hp := congrArg (fun μ : Measure (ℕ → E) => μ s) hIndependent
    rwa [Measure.restrict_apply hS, inter_self, Measure.smul_apply, smul_eq_mul, ← hMass] at hp
  have hReal := congrArg ENNReal.toReal hSelf
  rw [ENNReal.toReal_mul] at hReal
  have hCases := mul_eq_zero.mp (show (P s).toReal * ((P s).toReal - 1) = 0 by nlinarith)
  have hFinite : P s ≠ ∞ := measure_ne_top P s
  rw [eventuallyEmptyOrUniv_iff']
  rcases hCases with h0 | h1
  · apply Or.inl
    exact ae_eq_empty.mpr (by simpa [h0] using (ENNReal.ofReal_toReal hFinite).symm)
  · apply Or.inr
    have hOne : (P s).toReal = 1 := sub_eq_zero.mp h1
    have hFull : P s = 1 := by simpa [hOne] using (ENNReal.ofReal_toReal hFinite).symm
    exact ae_eq_univ.mpr ((mem_ae_iff_prob_eq_one hS).mpr hFull)

end WP.Probability.SpineClassical
