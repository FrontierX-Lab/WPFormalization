import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ShiftedInverseLowMode
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MovingResolventCalculus

/-! The exact pole-removed quotient resolvent is the original shifted
inverse evaluated at a common continuous multiplier with a clamped branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology CStarAlgebra InnerProductSpace

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Spectral.ModelZeta WP.V5.Task2.CriticalMoving.PartialSpectral

/-- Extend the continuous spectral branch to the whole real line. The upper
clamp avoids the low-mode denominator even at its exact pole. -/
def continuousBranchClamp (x : ℝ) : ℝ := max 0 (min x (4 / 5))

private theorem continuousBranchClamp_continuous : Continuous continuousBranchClamp :=
  continuous_const.max (continuous_id.min continuous_const)

private theorem continuousBranchClamp_bounds (x : ℝ) :
    0 ≤ continuousBranchClamp x ∧ continuousBranchClamp x ≤ 4 / 5 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

private theorem continuousBranchClamp_eq (x : ℝ) (h₀ : 0 ≤ x) (h₁ : x ≤ 4 / 5) :
    continuousBranchClamp x = x := by
  rw [continuousBranchClamp, min_eq_left h₁, max_eq_right h₀]

/-- The scalar factor for the exact reduced resolvent of the shifted graph. -/
def clampedReducedFactor (v : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  ((1 - lowInverseCutoff v x : ℝ) : ℂ) /
    (1 - (z * (1 - z) + 1) * (continuousBranchClamp x : ℂ))

/-- The quotient scalar extends continuously on the common interval jointly
in the physical small energy and in the original right-half-plane parameter. -/
theorem clampedReducedFactor_joint_continuous :
    Continuous (fun p : (Ico (0 : ℝ) (1 / 4) × rightHalfPlane (1 / 2)) × ℝ =>
      clampedReducedFactor p.1.1.val p.1.2.val p.2) := by
  have hV : Continuous (fun p : (Ico (0 : ℝ) (1 / 4) × rightHalfPlane (1 / 2)) × ℝ =>
      p.1.1.val) := continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hZ : Continuous (fun p : (Ico (0 : ℝ) (1 / 4) × rightHalfPlane (1 / 2)) × ℝ =>
      p.1.2.val) := continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hNv : ∀ v : Ico (0 : ℝ) (1 / 4), (v.val + 1)⁻¹ - 4 / 5 ≠ 0 := fun v =>
    sub_ne_zero.mpr (inverse_quarter_lt_small _ v.property.1 v.property.2).ne'
  have hCut : Continuous (fun p : (Ico (0 : ℝ) (1 / 4) × rightHalfPlane (1 / 2)) × ℝ =>
      lowInverseCutoff p.1.1.val p.2) :=
    Real.smoothTransition.continuous.comp ((continuous_snd.sub continuous_const).div
      (((hV.add continuous_const).inv₀ (fun p =>
        (add_pos_of_nonneg_of_pos p.1.1.property.1 zero_lt_one).ne')).sub continuous_const) (fun p => hNv p.1.1))
  apply Continuous.div (Complex.continuous_ofReal.comp (continuous_const.sub hCut))
  · exact continuous_const.sub ((hZ.mul (continuous_const.sub hZ) |>.add continuous_const).mul
      (Complex.continuous_ofReal.comp (continuousBranchClamp_continuous.comp continuous_snd)))
  · intro p
    have hX := continuousBranchClamp_bounds p.2
    exact quarter_clamped_resolvent_denominator_ne _ p.1.2.property hX.1 hX.2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Evaluating on the original shifted inverse removes the genuine orthogonal
small-mode projection and returns the exact reduced resolvent away from the pole. -/
theorem clampedReducedFactor_cfc_eq_projected_resolvent
    (A : V →ₗ.[ℂ] V) (R : V →L[ℂ] V) (hR : IsSelfAdjoint R)
    (hRange : spectrum ℝ R ⊆ InverseSpectrumInterval)
    (hRight : ∀ y, ∃ hy : R y ∈ A.domain, A ⟨R y, hy⟩ + R y = y)
    (hLeft : ∀ y : A.domain, R (A y + (y : V)) = (y : V))
    (v : ℝ) (hv : 0 ≤ v) (hvq : v < 1 / 4)
    (hSpectrum : spectrum ℝ R ⊆ Iic (4 / 5 : ℝ) ∪ {(v + 1)⁻¹})
    (P : V →L[ℂ] V) (hP : IsSelfAdjoint P)
    (hPmem : ∀ x, P x ∈ eigenspace A v) (hPfix : ∀ x ∈ eigenspace A v, P x = x)
    (z : ℂ) (hz : z ∈ rightHalfPlane (1 / 2))
    (hRes : IsResolventAt A (z * (1 - z))) :
    cfc (fun x : ℂ => (x.re : ℂ) * clampedReducedFactor v z x.re) R =
      (partialResolvent A (z * (1 - z))).comp (1 - P) := by
  let w := z * (1 - z)
  let m (x : ℂ) := clampedReducedFactor v z x.re
  let k (x : ℂ) := 1 - (w + 1) * x
  let χ (x : ℂ) := (lowInverseCutoff v x.re : ℂ)
  let B := cfc m R
  have hm : Continuous m := by
    have hc := clampedReducedFactor_joint_continuous.comp
      ((continuous_const
        (y := ((⟨v, ⟨hv, hvq⟩⟩, ⟨z, hz⟩) : Ico (0 : ℝ) (1 / 4) × rightHalfPlane (1 / 2)))).prodMk
        Complex.continuous_re)
    exact hc
  have hk : Continuous k := continuous_const.sub (continuous_id.const_mul _)
  have hχ : Continuous χ := Complex.continuous_ofReal.comp (Real.smoothTransition.continuous.comp
    ((Complex.continuous_re.sub continuous_const).div_const _))
  have hP' : cfc χ R = P :=
    (cfc_real_eq_complex (lowInverseCutoff v) hR).symm.trans
      (lowInverseCutoff_cfc_eq_actual_projection A R hR hRight hLeft v hv hvq hSpectrum
        P hP hPmem hPfix)
  have hkR : cfc k R = 1 - (w + 1) • R := by
    rw [show k = (fun r : ℂ => 1 - (w + 1) * r) from rfl,
      cfc_sub (fun _ : ℂ => 1) (fun r : ℂ => (w + 1) * r) R
        continuousOn_const (continuousOn_id.const_mul _), cfc_const_one ℂ R hR.isStarNormal,
      cfc_const_mul_id _ _ hR.isStarNormal]
  have hOn (x : ℂ) (hx : x ∈ spectrum ℂ R) : k x * m x = 1 - χ x := by
    have hReal : x = (x.re : ℂ) := hR.mem_spectrum_eq_re hx
    have hx' : x.re ∈ spectrum ℝ R := hR.spectrumRestricts.apply_mem hx
    have h₀ := (hRange hx').1
    rcases hSpectrum hx' with hq | hp
    · have hEq := continuousBranchClamp_eq x.re h₀ hq
      have hD := quarter_clamped_resolvent_denominator_ne z hz h₀ hq
      change (1 - (w + 1) * x) *
        (((1 - lowInverseCutoff v x.re : ℝ) : ℂ) /
          (1 - (w + 1) * (continuousBranchClamp x.re : ℂ))) = 1 - (lowInverseCutoff v x.re : ℂ)
      rw [hEq, show 1 - (w + 1) * x = 1 - (w + 1) * (x.re : ℂ) from congrArg (fun t : ℂ => 1 - (w + 1) * t) hReal]
      rw [Complex.ofReal_sub, Complex.ofReal_one]
      exact (mul_comm _ _).trans (div_mul_cancel₀ _ hD)
    · have hp' : x.re = (v + 1)⁻¹ := hp
      have hz' := lowInverseCutoff_at_small v hv hvq
      simp [m, χ, clampedReducedFactor, hp', hz']
  have hKB : (1 - (w + 1) • R) * B = 1 - P := by
    rw [← hkR, show B = cfc m R from rfl, ← cfc_mul _ _ _ hk.continuousOn hm.continuousOn,
      ← hP', ← cfc_const_one ℂ R hR.isStarNormal,
      ← cfc_sub (fun _ : ℂ => 1) χ R continuousOn_const hχ.continuousOn]
    exact cfc_congr hOn
  have hRB : cfc (fun x : ℂ => (x.re : ℂ) * m x) R = R * B := by
    have hId : cfc (fun x : ℂ => (x.re : ℂ)) R = R := by
      rw [← cfc_real_eq_complex (fun x : ℝ => x) hR, cfc_id' ℝ R hR]
    have hRe : ContinuousOn (fun x : ℂ => (x.re : ℂ)) (spectrum ℂ R) :=
      (Complex.continuous_ofReal.comp Complex.continuous_re).continuousOn
    rw [cfc_mul (fun x : ℂ => (x.re : ℂ)) m R hRe hm.continuousOn, hId]
  rw [hRB]
  ext y : 1
  have hBy : B y - (w + 1) • R (B y) = (1 - P) y := by
    have h := congrArg (fun T : V →L[ℂ] V => T y) hKB
    exact h
  obtain ⟨hD, hAY⟩ := hRight (B y)
  let u : A.domain := ⟨R (B y), hD⟩
  have hEq : A u - w • (u : V) = (1 - P) y := by
    have hAy : A u + R (B y) = B y := hAY
    change A u - w • R (B y) = (1 - P) y
    rw [show A u = B y - R (B y) from eq_sub_of_add_eq hAy,
      show B y - R (B y) - w • R (B y) = B y - (w + 1) • R (B y) by
        rw [add_smul, one_smul]; abel]
    exact hBy
  have h := partialResolvent_left A w hRes u
  rw [hEq] at h
  exact h.symm

end WP.V5.Spectral.SchulzeExact
