import Papers.WP.Proof.Geometry.FrameSeparation

noncomputable section
open scoped MatrixGroups UpperHalfPlane
open Set

namespace WP.Geometry.HyperbolicCollar
open HyperbolicModel.Axial Classification

theorem conjugateAxis_one : conjugateAxis (1 : SL(2, ℝ)) = axis := by
  funext t
  exact one_smul _ _

theorem disjoint_frames_smul (P U V : SL(2, ℝ))
    (h : Disjoint (range (conjugateAxis U)) (range (conjugateAxis V))) :
    Disjoint (range (conjugateAxis (P * U))) (range (conjugateAxis (P * V))) := by
  rw [Set.disjoint_left]
  rintro z ⟨s, hs⟩ ⟨t, ht⟩
  have he : conjugateAxis U s = conjugateAxis V t := by
    apply (isometry_smul ℍ P).injective
    simpa only [conjugateAxis, mul_smul] using hs.trans ht.symm
  exact Set.disjoint_left.mp h (mem_range_self s) ⟨t, he.symm⟩

theorem two_frame_width_separation (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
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
  let := conjugatedGroup_free Γ P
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
  have h := standard_width_sum_le_frame_distance H a b ha hb hA' R hB' h₀' h₁' h₂' s t
  have hdist : dist (axis s) (conjugateAxis R t) =
      dist (conjugateAxis P s) (conjugateAxis Q t) := by
    rw [← (isometry_smul ℍ P).dist_eq]
    simp only [conjugateAxis, R, mul_smul, smul_inv_smul]
  rwa [hdist] at h

/-- A representation-free statement for the previously constructed actual
canonical axes and metric translation lengths of arbitrary hyperbolic deck
matrices. The original three nonintersection conditions are retained. -/
theorem actual_hyperbolic_axes_separation (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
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
    · exact (congrArg (fun M : SL(2, ℝ) => M • z) he).trans (HyperbolicModel.Axial.neg_smul _ z)
  have hactB (z : ℍ) : (B : SL(2, ℝ)) • z = (Q * diagonal (traceLength B) * Q⁻¹) • z := by
    rcases conjugator_spec B hB with he | he
    · exact congrArg (fun M : SL(2, ℝ) => M • z) he
    · exact (congrArg (fun M : SL(2, ℝ) => M • z) he).trans (HyperbolicModel.Axial.neg_smul _ z)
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
  have h := two_frame_width_separation Γ P Q (traceLength A) (traceLength B)
    (traceLength_pos A hA) (traceLength_pos B hB) hAm hBm h₀ h₁' h₂' s t
  simpa only [translationLength_eq_traceLength A hA, translationLength_eq_traceLength B hB,
    hyperbolicAxis, P, Q] using h

end WP.Geometry.HyperbolicCollar
