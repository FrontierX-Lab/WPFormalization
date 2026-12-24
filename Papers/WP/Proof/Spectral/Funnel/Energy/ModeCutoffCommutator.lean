import Papers.WP.Proof.Spectral.Funnel.Energy.ModeHalfLine

/-! The exact commutator of the radial cutoff on the genuine physical
Fourier modes in Appendix K.3. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.FunnelModes

open WP.V5.Stage1.FermiCollar WP.V5.Task2.CriticalMoving
open WP.Geometry.HyperbolicModel Axial Axial.Classification
open scoped UpperHalfPlane MatrixGroups

/-- The ordinary product rule for any radial graph state. -/
theorem radial_operator_cutoff_commutator (b : ℝ → ℂ) (hb : ContDiff ℝ 2 b)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (q r : ℝ) :
    let bCut := fun x => χ x • b x;
    -deriv (deriv bCut) r + q • bCut r - χ r • (-deriv (deriv b) r + q • b r) =
      -deriv (deriv χ) r • b r - (2 * deriv χ r) • deriv b r := by
  dsimp only
  let bCut := fun x => χ x • b x
  have hbD : Differentiable ℝ b := hb.differentiable (by norm_num)
  have hχD : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv] at hχ hb
  have hbDD := hb.2.2.differentiable (by norm_num)
  have hχDD := hχ.2.2.differentiable (by norm_num)
  have hD' : deriv bCut = fun x => deriv χ x • b x + χ x • deriv b x := by
    funext x
    change deriv (χ • b) x = _
    simpa only [add_comm] using ((hχD x).hasDerivAt.smul (hbD x).hasDerivAt).deriv
  have hD'' := (((hχDD r).hasDerivAt.smul (hbD r).hasDerivAt).add
    ((hχD r).hasDerivAt.smul (hbDD r).hasDerivAt)).deriv
  change deriv (fun x => deriv χ x • b x + χ x • deriv b x) r = _ at hD''
  change -deriv (deriv bCut) r + q • bCut r - χ r • (-deriv (deriv b) r + q • b r) = _
  rw [hD', hD'']
  dsimp only [bCut]
  module

/-- The conjugated mode equation yields the exact two commutator terms
after applying a real radial cutoff. -/
theorem actual_mode_cutoff_commutator
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u : ActualPDE.Surface Γ → ℂ) (k : ℝ)
    (hu : ActualPDE.IsEigenSection Γ (1 / 4 - k ^ 2) u) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ 2 χ) (m : ℤ) (r : ℝ) :
    let s := translationLength (γ : SL(2, ℝ))
    let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
    let b := fun x => Real.sqrt (s * Real.cosh x) • actualRadialCoefficient v m x
    let q := k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh r ^ 2
    let bCut := fun x => χ x • b x;
    -deriv (deriv bCut) r + q • bCut r =
      -deriv (deriv χ) r • b r - (2 * deriv χ r) • deriv b r := by
  dsimp only
  let s := translationLength (γ : SL(2, ℝ))
  let v := complexConjugatedFermiPullback Γ u (conjugator γ hγ) s
  let b := fun x => Real.sqrt (s * Real.cosh x) • actualRadialCoefficient v m x
  let q := k ^ 2 + (1 / 4 + 4 * Real.pi ^ 2 * (m : ℝ) ^ 2 / s ^ 2) / Real.cosh r ^ 2
  let bCut := fun x => χ x • b x
  have hs : 0 < s := translationLength_pos _ hγ
  have hb := conjugated_mode_contDiff_two s hs v (actual_fermi_pullback_contDiff Γ u _ hu
    (conjugator γ hγ) s hs) m
  change ContDiff ℝ 2 b at hb
  have hODE := actual_eigenfunction_mode_K13 Γ u k hu γ hγ m r
  change -deriv (deriv b) r + q • b r = 0 at hODE
  simpa only [hODE, smul_zero, sub_zero] using radial_operator_cutoff_commutator b hb χ hχ q r

end WP.V5.Spectral.FunnelModes
