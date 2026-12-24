import Papers.WP.Proof.V5.ShortCurves.Proofs.NativeSeparation.RawLift
import Papers.WP.Proof.Geometry.TwoFrameSeparation

noncomputable section
open scoped MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.NativeSeparation
open Set Metric WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

lemma trace_gap_of_signed_mem (Γ : Subgroup SL(2, ℝ))
    (htrace : ∀ M ∈ Γ, 2 ≤ |Matrix.trace M.val|) (M : SL(2, ℝ))
    (hM : M ∈ Γ ∨ -M ∈ Γ) : 2 ≤ |Matrix.trace M.val| := by
  rcases hM with hM | hM
  · exact htrace M hM
  · simpa only [Matrix.SpecialLinearGroup.coe_neg,Matrix.trace_neg,abs_neg] using htrace (-M) hM

theorem trace_gap_frame_separation (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ]
    (htrace : ∀ M ∈ Γ, 2 ≤ |Matrix.trace M.val|)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hA : diagonal a ∈ Γ ∨ -diagonal a ∈ Γ) (P : SL(2, ℝ))
    (hB : P * diagonal b * P⁻¹ ∈ Γ ∨ -(P * diagonal b * P⁻¹) ∈ Γ)
    (h₀ : Disjoint (range axis) (range (conjugateAxis P)))
    (h₁ : Disjoint (range (conjugateAxis P)) (range (conjugateAxis (diagonal a * P))))
    (h₂ : Disjoint (range axis) (range (conjugateAxis (P * diagonal b * P⁻¹))))
    (s t : ℝ) :
    Real.arsinh (1 / Real.sinh (a / 2)) + Real.arsinh (1 / Real.sinh (b / 2)) ≤
      dist (axis s) (conjugateAxis P t) := by
  have hC := frameSeparation_abs_gt_one Γ a b ha.ne' hb.ne' hA P hB h₀
  rcases lt_abs.mp hC with hC | hC
  · exact standard_width_sum_le_frame_distance_of_one_lt P hC a b ha hb h₁ h₂
      (trace_gap_of_signed_mem Γ htrace _ (signed_mem_mul_inv Γ _ _ hA hB)) s t
  · let Q := P * quarterTurn
    have hQ : 1 < frameSeparation Q := by
      dsimp only [Q]
      rw [frameSeparation_quarterTurn]
      exact hC
    have hB' : Q * diagonal b * Q⁻¹ ∈ Γ ∨ -(Q * diagonal b * Q⁻¹) ∈ Γ := by
      dsimp only [Q]
      rw [quarterTurn_frameTranslation]
      exact signed_mem_inv Γ _ hB
    have h₁' : Disjoint (range (conjugateAxis Q))
        (range (conjugateAxis (diagonal a * Q))) := by
      dsimp [Q]
      rw [← mul_assoc, range_conjugateAxis_quarterTurn, range_conjugateAxis_quarterTurn]
      exact h₁
    have h₂' : Disjoint (range axis) (range (conjugateAxis (Q * diagonal b * Q⁻¹))) := by
      dsimp only [Q]
      rw [quarterTurn_frameTranslation]
      exact disjoint_axis_inverse _ h₂
    have h := standard_width_sum_le_frame_distance_of_one_lt Q hQ a b ha hb h₁' h₂'
      (trace_gap_of_signed_mem Γ htrace _ (signed_mem_mul_inv Γ _ _ hA hB')) s (-t)
    simpa only [Q, conjugateAxis_quarterTurn, neg_neg] using h

theorem trace_gap_two_frame_separation (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ]
    (htrace : ∀ M ∈ Γ, 2 ≤ |Matrix.trace M.val|)
    (P Q : SL(2, ℝ)) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hA : P * diagonal a * P⁻¹ ∈ Γ ∨ -(P * diagonal a * P⁻¹) ∈ Γ)
    (hB : Q * diagonal b * Q⁻¹ ∈ Γ ∨ -(Q * diagonal b * Q⁻¹) ∈ Γ)
    (h₀ : Disjoint (range (conjugateAxis P)) (range (conjugateAxis Q)))
    (h₁ : Disjoint (range (conjugateAxis Q))
      (range (conjugateAxis ((P * diagonal a * P⁻¹) * Q))))
    (h₂ : Disjoint (range (conjugateAxis P))
      (range (conjugateAxis ((Q * diagonal b * Q⁻¹) * P))))
    (s t : ℝ) :
    Real.arsinh (1 / Real.sinh (a / 2)) + Real.arsinh (1 / Real.sinh (b / 2)) ≤
      dist (conjugateAxis P s) (conjugateAxis Q t) := by
  let H := conjugatedGroup Γ P
  let := conjugatedGroup_discrete Γ P
  have htraceH (M : SL(2, ℝ)) (hM : M ∈ H) : 2 ≤ |Matrix.trace M.val| := by
    have h := htrace (P*M*P⁻¹) hM
    rwa [trace_conjugate M P] at h
  let R := P⁻¹ * Q
  have hA' : diagonal a ∈ H ∨ -diagonal a ∈ H := by
    change (P * diagonal a * P⁻¹ ∈ Γ) ∨ (P * (-diagonal a) * P⁻¹ ∈ Γ)
    simpa only [mul_neg, neg_mul] using hA
  have hnorm : P * (R * diagonal b * R⁻¹) * P⁻¹ = Q * diagonal b * Q⁻¹ := by
    dsimp [R]
    group
  have hB' : R * diagonal b * R⁻¹ ∈ H ∨ -(R * diagonal b * R⁻¹) ∈ H := by
    change P * (R * diagonal b * R⁻¹) * P⁻¹ ∈ Γ ∨
      P * (-(R * diagonal b * R⁻¹)) * P⁻¹ ∈ Γ
    simpa only [mul_neg, neg_mul, hnorm] using hB
  have h₀' : Disjoint (range axis) (range (conjugateAxis R)) := by
    have h := disjoint_frames_smul P⁻¹ _ _ h₀
    simpa only [inv_mul_cancel, conjugateAxis_one, R] using h
  have h₁' : Disjoint (range (conjugateAxis R)) (range (conjugateAxis (diagonal a * R))) := by
    have h := disjoint_frames_smul P⁻¹ _ _ h₁
    have he : P⁻¹ * ((P * diagonal a * P⁻¹) * Q) = diagonal a * R := by dsimp [R]; group
    simpa only [he, R] using h
  have h₂' : Disjoint (range axis) (range (conjugateAxis (R * diagonal b * R⁻¹))) := by
    have h := disjoint_frames_smul P⁻¹ _ _ h₂
    have he : P⁻¹ * ((Q * diagonal b * Q⁻¹) * P) = R * diagonal b * R⁻¹ := by
      dsimp [R]
      group
    simpa only [he, inv_mul_cancel, conjugateAxis_one] using h
  have h := trace_gap_frame_separation H htraceH a b ha hb hA' R hB' h₀' h₁' h₂' s t
  have hdist : dist (axis s) (conjugateAxis R t) =
      dist (conjugateAxis P s) (conjugateAxis Q t) := by
    rw [← (isometry_smul ℍ P).dist_eq]
    simp only [conjugateAxis, R, mul_smul, smul_inv_smul]
  rwa [hdist] at h

theorem trace_gap_hyperbolic_axes_separation (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ]
    (htrace : ∀ M ∈ Γ, 2 ≤ |Matrix.trace M.val|)
    (A B : Γ) (hA : 2 < |Matrix.trace (A : SL(2, ℝ)).val|)
    (hB : 2 < |Matrix.trace (B : SL(2, ℝ)).val|)
    (h₀ : Disjoint (range (hyperbolicAxis A hA)) (range (hyperbolicAxis B hB)))
    (h₁ : Disjoint (range (hyperbolicAxis B hB))
      (range (fun t => (A : SL(2, ℝ)) • hyperbolicAxis B hB t)))
    (h₂ : Disjoint (range (hyperbolicAxis A hA))
      (range (fun t => (B : SL(2, ℝ)) • hyperbolicAxis A hA t))) (s t : ℝ) :
    Real.arsinh (1 / Real.sinh (translationLength (A : SL(2, ℝ)) / 2)) +
      Real.arsinh (1 / Real.sinh (translationLength (B : SL(2, ℝ)) / 2)) ≤
      dist (hyperbolicAxis A hA s) (hyperbolicAxis B hB t) := by
  let P := conjugator A hA
  let Q := conjugator B hB
  have hAm : P * diagonal (traceLength A) * P⁻¹ ∈ Γ ∨
      -(P * diagonal (traceLength A) * P⁻¹) ∈ Γ := by
    rcases conjugator_spec A hA with he | he
    · left; rw [← he]; exact A.property
    · right; rw [← he]; exact A.property
  have hBm : Q * diagonal (traceLength B) * Q⁻¹ ∈ Γ ∨
      -(Q * diagonal (traceLength B) * Q⁻¹) ∈ Γ := by
    rcases conjugator_spec B hB with he | he
    · left; rw [← he]; exact B.property
    · right; rw [← he]; exact B.property
  have hactA (z : ℍ) : (A : SL(2, ℝ)) • z = (P * diagonal (traceLength A) * P⁻¹) • z := by
    rcases conjugator_spec A hA with he | he
    · exact congrArg (fun M : SL(2, ℝ) => M • z) he
    · exact (congrArg (fun M : SL(2, ℝ) => M • z) he).trans (WP.Geometry.HyperbolicModel.Axial.neg_smul _ z)
  have hactB (z : ℍ) : (B : SL(2, ℝ)) • z = (Q * diagonal (traceLength B) * Q⁻¹) • z := by
    rcases conjugator_spec B hB with he | he
    · exact congrArg (fun M : SL(2, ℝ) => M • z) he
    · exact (congrArg (fun M : SL(2, ℝ) => M • z) he).trans (WP.Geometry.HyperbolicModel.Axial.neg_smul _ z)
  have h₁' : Disjoint (range (conjugateAxis Q))
      (range (conjugateAxis ((P * diagonal (traceLength A) * P⁻¹) * Q))) := by
    have hf : (fun t => (A : SL(2, ℝ)) • hyperbolicAxis B hB t) =
        conjugateAxis ((P * diagonal (traceLength A) * P⁻¹) * Q) := by
      funext t
      rw [hactA]
      change (P * diagonal (traceLength A) * P⁻¹) • (Q • axis t) =
        ((P * diagonal (traceLength A) * P⁻¹) * Q) • axis t
      simp only [mul_smul]
    rw [hf] at h₁
    exact h₁
  have h₂' : Disjoint (range (conjugateAxis P))
      (range (conjugateAxis ((Q * diagonal (traceLength B) * Q⁻¹) * P))) := by
    have hf : (fun t => (B : SL(2, ℝ)) • hyperbolicAxis A hA t) =
        conjugateAxis ((Q * diagonal (traceLength B) * Q⁻¹) * P) := by
      funext t
      rw [hactB]
      change (Q * diagonal (traceLength B) * Q⁻¹) • (P • axis t) =
        ((Q * diagonal (traceLength B) * Q⁻¹) * P) • axis t
      simp only [mul_smul]
    rw [hf] at h₂
    exact h₂
  have h := trace_gap_two_frame_separation Γ htrace P Q (traceLength A) (traceLength B)
    (traceLength_pos A hA) (traceLength_pos B hB) hAm hBm h₀ h₁' h₂' s t
  simpa only [translationLength_eq_traceLength A hA, translationLength_eq_traceLength B hB,
    hyperbolicAxis, P, Q] using h

end WP.V5.Stage1.NativeSeparation
