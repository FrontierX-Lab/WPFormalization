import Papers.WP.Proof.Spectral.OperatorFormCore.BoundedIsolatedSpectralProjection
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-! Bounded reciprocal inversion away from a finite upper part of the
bounded spectrum, using continuous functional calculus on the same Hilbert space. -/

noncomputable section
set_option autoImplicit false
open Filter Function Metric Set
open scoped BigOperators CStarAlgebra Topology

namespace WP.V5.Spectral.OperatorFormCore

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The bounded inverse of (1-R) on the complementary range. Its product
with (R) has the norm of the high-energy reciprocal function. -/
theorem exists_highEnergy_bounded_inverse
    (R : H →L[ℂ] H) (hR : IsSelfAdjoint R) (a b : ℝ)
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hSpec : spectrum ℝ R ⊆ Icc 0 1)
    (hGap : ∀ x ∈ spectrum ℝ R, x ≤ a ∨ b ≤ x)
    (s : Finset ℝ) (hSet : ∀ x, x ∈ s ↔ x ∈ spectrum ℝ R ∧ b ≤ x) :
    ∃ B : H →L[ℂ] H, ‖R * B‖ ≤ a / (1 - a) ∧
      ∀ u : H, (∀ x ∈ s, ∀ v : H, R v = (x : ℂ) • v → inner ℂ v u = 0) →
        B u - R (B u) = u := by
  classical
  have ha₁ : a < 1 := hab.trans_le hb
  have hNear (x : s) : ∃ δ : ℝ, 0 < δ ∧
      ∀ y ∈ spectrum ℝ R, |y - x.val| < δ → y = x.val := by
    let O := Ioi a ∩ ((↑(s.erase x.val) : Set ℝ))ᶜ
    have hO : IsOpen O := isOpen_Ioi.inter ((s.erase x.val).finite_toSet.isClosed.isOpen_compl)
    have hxO : x.val ∈ O := ⟨hab.trans_le ((hSet _).mp x.property).2, by simp⟩
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hxO)
    refine ⟨δ, hδ, fun y hy hD => ?_⟩
    have hB : y ∈ O := hd (by rwa [mem_ball, Real.dist_eq])
    have hyb := (hGap y hy).resolve_left (not_le_of_gt hB.1)
    have hys := (hSet y).mpr ⟨hy, hyb⟩
    by_contra h
    exact hB.2 (Finset.mem_erase.mpr ⟨h,hys⟩)
  choose δ hδ hDist using hNear
  let φ (x : s) (y : ℝ) := max (1 - |y - x.val| / δ x) 0
  have hφ (x : s) : Continuous (φ x) :=
    (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const _)).max continuous_const
  have hφSpec (x : s) (y : ℝ) (hy : y ∈ spectrum ℝ R) :
      φ x y = if y = x.val then 1 else 0 := by
    by_cases h : y = x.val
    · simp [φ, h]
    · have hh : δ x ≤ |y - x.val| :=
        le_of_not_gt (fun hlt => h (hDist x y hy hlt))
      have hOne : 1 ≤ |y - x.val| / δ x :=
        (le_div_iff₀ (hδ x)).mpr (by simpa only [one_mul] using hh)
      rw [ite_eq_right h]
      unfold φ
      exact max_eq_right (sub_nonpos.mpr hOne)
  let proj (x : s) : H →L[ℂ] H := cfc (φ x) R
  have hProjEig (x : s) (v : H) : R (proj x v) = (x.val : ℂ) • proj x v := by
    let D : H →L[ℂ] H := R - algebraMap ℝ (H →L[ℂ] H) x.val
    have hD : cfc (fun t : ℝ => t - x.val) R = D := by
      unfold D
      rw [cfc_sub (fun t : ℝ => t) (fun _ => x.val), cfc_id' ℝ R hR, cfc_const x.val R hR]
    have hMul : D * proj x = 0 := by
      change D * cfc (φ x) R = 0
      rw [← hD, ← cfc_mul (fun t : ℝ => t - x.val) (φ x) R
        ((continuous_id.sub continuous_const) : Continuous (fun t : ℝ => t-x.val)).continuousOn
        (hφ x).continuousOn]
      apply (cfc_congr ?_).trans (cfc_const_zero ℝ R)
      intro y hy
      change (y - x.val) * φ x y = 0
      rw [hφSpec x y hy]
      by_cases h : y = x.val <;> simp [h]
    have hApp := congrArg (fun T : H →L[ℂ] H => T v) hMul
    change R (proj x v) - (x.val : ℂ) • proj x v = 0 at hApp
    exact sub_eq_zero.mp hApp
  let ρ (y : ℝ) := ∑ x : s, φ x y
  have hρ : Continuous ρ := continuous_finsetSum _ (fun x _ => hφ x)
  have hρSpec (y : ℝ) (hy : y ∈ spectrum ℝ R) : ρ y = if b ≤ y then 1 else 0 := by
    by_cases h : b ≤ y
    · let i : s := ⟨y, (hSet y).mpr ⟨hy,h⟩⟩
      rw [ite_eq_left h]
      change (∑ x : s, φ x y) = 1
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      · rw [hφSpec i y hy, ite_eq_left rfl]
      · intro x _ hxi
        rw [hφSpec x y hy, ite_eq_right (fun h' => hxi (Subtype.ext h'.symm))]
    · rw [ite_eq_right h]
      change (∑ x : s, φ x y) = 0
      apply Finset.sum_eq_zero
      intro x _
      have he : y ≠ x.val := fun hyx => h (hyx.symm ▸ ((hSet x.val).mp x.property).2)
      rw [hφSpec x y hy, ite_eq_right he]
  have hSum : cfc ρ R = ∑ x : s, proj x := by
    have hρ' : ρ = ∑ x : s, φ x := by funext y; simp [ρ]
    rw [hρ', cfc_sum_univ φ R (fun x => (hφ x).continuousOn)]
  let ψ (y : ℝ) := (1 - ρ y) / (1 - min y a)
  have hψ : Continuous ψ :=
    (continuous_const.sub hρ).div (continuous_const.sub (continuous_id.min continuous_const))
      (fun y => ne_of_gt (sub_pos.mpr ((min_le_right y a).trans_lt ha₁)))
  let B := cfc ψ R
  refine ⟨B, ?_, ?_⟩
  · change ‖R * cfc ψ R‖ ≤ _
    have hE := (cfc_mul (fun x : ℝ => x) ψ R continuousOn_id hψ.continuousOn).symm
    rw [cfc_id' ℝ R hR] at hE
    rw [hE]
    apply norm_cfc_le (div_nonneg ha (sub_nonneg_of_le ha₁.le))
    intro y hy
    have hY := hSpec hy
    have hρ' := hρSpec y hy
    rcases hGap y hy with hyA | hyB
    · have hn : ¬ b ≤ y := not_le_of_gt (hyA.trans_lt hab)
      rw [ite_eq_right hn] at hρ'
      change ‖y * ((1 - ρ y) / (1 - min y a))‖ ≤ _
      rw [hρ', sub_zero, min_eq_left hyA, mul_one_div, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hY.1 (by linarith))]
      exact div_le_div₀ ha hyA (sub_pos.mpr ha₁) (sub_le_sub_left hyA 1)
    · rw [ite_eq_left hyB] at hρ'
      change ‖y * ((1 - ρ y) / (1 - min y a))‖ ≤ _
      rw [hρ', sub_self, zero_div, mul_zero, norm_zero]
      exact div_nonneg ha (sub_nonneg_of_le ha₁.le)
  · intro u hu
    have hProjected (x : s) : proj x u = 0 := by
      have hSym : (proj x).IsSymmetric :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (IsSelfAdjoint.cfc (R := ℝ))
      have h := hSym (proj x u) u
      change inner ℂ (proj x (proj x u)) u = inner ℂ (proj x u) (proj x u) at h
      exact inner_self_eq_zero.mp (h.symm.trans (hu x.val x.property _ (hProjEig x _)))
    have hB : (1 - R) * B = 1 - cfc ρ R := by
      change (1 - R) * cfc ψ R = _
      let g (x : ℝ) := 1 - x
      have hg : Continuous g := by
        unfold g
        fun_prop
      have hG : cfc g R = 1 - R := by
        unfold g
        rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) (fun x : ℝ => x) R continuousOn_const continuousOn_id,
          cfc_id' ℝ R hR, cfc_const_one ℝ R]
      have hG' : cfc (fun x : ℝ => 1-ρ x) R = 1 - cfc ρ R := by
        rw [cfc_sub (fun _ : ℝ => (1 : ℝ)) ρ R continuousOn_const hρ.continuousOn, cfc_const_one ℝ R]
      rw [← hG, ← cfc_mul g ψ R hg.continuousOn hψ.continuousOn, ← hG']
      apply cfc_congr
      intro y hy
      change (1 - y) * ((1 - ρ y) / (1 - min y a)) = 1 - ρ y
      rcases hGap y hy with hyA | hyB
      · rw [min_eq_left hyA, ← mul_div_assoc, mul_div_cancel_left₀ _ (ne_of_gt (sub_pos.mpr (hyA.trans_lt ha₁)))]
      · rw [hρSpec y hy, ite_eq_left hyB, sub_self, zero_div, mul_zero]
    have hc := congrArg (fun T : H →L[ℂ] H => T u) hB
    change B u - R (B u) = u - cfc ρ R u at hc
    rw [hSum, sum_apply, Finset.sum_eq_zero (fun x _ => hProjected x),
      sub_zero] at hc
    exact hc

end WP.V5.Spectral.OperatorFormCore
