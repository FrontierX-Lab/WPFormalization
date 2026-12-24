import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MovingPoleDividedDifference
import Mathlib.Analysis.Complex.RemovableSingularity

/-! The true pole of the separated original end comparison is removed
by a jointly continuous spectral divided difference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private abbrev SpectralHalfPlane := {z : ℂ | (1/2 : ℝ) < z.re}


private theorem other_spectral_root_outside (p z : SpectralHalfPlane) :
    z.val - (1 - p.val) ≠ 0 := by
  intro h
  have h' := congrArg Complex.re (sub_eq_zero.mp h)
  rw [Complex.sub_re,Complex.one_re] at h'
  have hp : (1/2 : ℝ) < p.val.re := p.property
  have hz : (1/2 : ℝ) < z.val.re := z.property
  linarith

private theorem spectral_roots_difference (p z : ℂ) :
    p * (1 - p) - z * (1 - z) = (z - p) * (z - (1 - p)) := by ring

/-- A genuine relative trace regular at the small pole determines the
coefficient of the factorized rank-one term by its cleared identity. -/
theorem separated_end_trace_pole_match
    (p : SpectralHalfPlane) (W B : SpectralHalfPlane → ℂ) (m : ℂ)
    (hW : Continuous W) (hB : Continuous B)
    (U : Set SpectralHalfPlane) (hU : p ∈ closure U)
    (hEq : ∀ z ∈ U, (p.val * (1 - p.val) - z.val * (1 - z.val)) * W z = -(B z + m)) :
    B p = -m := by
  let F (z : SpectralHalfPlane) := (p.val * (1 - p.val) - z.val * (1 - z.val)) * W z
  have hVal : Continuous (fun z : SpectralHalfPlane => z.val) := continuous_subtype_val
  have hF : Continuous F :=
    (continuous_const.sub (hVal.mul (continuous_const.sub hVal))).mul hW
  have hG : Continuous (fun z => -(B z + m)) := (hB.add continuous_const).neg
  have hp := (show EqOn F (fun z => -(B z + m)) U from hEq).closure hF hG hU
  have hZero : B p + m = 0 := by
    simpa only [F,sub_self,zero_mul,neg_eq_zero] using hp.symm
  exact eq_neg_of_add_eq_zero_left hZero

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] [LocallyCompactSpace T]

/-- After the exact coefficient of the true pole is matched, the
factorized two-cutoff trace is holomorphic and jointly continuous. Its
initial values are the original sum with the full small pole removed. -/
theorem exists_reduced_separated_end_trace (p : T → SpectralHalfPlane) (hp : Continuous p)
    (A B : T → ℂ → ℂ)
    (hA : ∀ t, AnalyticOnNhd ℂ (A t) {z | (1/2 : ℝ) < z.re})
    (hB : ∀ t, AnalyticOnNhd ℂ (B t) {z | (1/2 : ℝ) < z.re})
    (hAC : ContinuousOn (fun q : T × ℂ => A q.1 q.2) {q | (1/2 : ℝ) < q.2.re})
    (hBC : ContinuousOn (fun q : T × ℂ => B q.1 q.2) {q | (1/2 : ℝ) < q.2.re}) :
    ∃ W : T → ℂ → ℂ,
      (∀ t, AnalyticOnNhd ℂ (W t) {z | (1/2 : ℝ) < z.re}) ∧
      Continuous (fun q : T × SpectralHalfPlane => W q.1 q.2.val) ∧
      ∀ (t : T) (z : SpectralHalfPlane), z ≠ p t →
        W t z.val = -A t z.val - (B t z.val - B t (p t).val) /
          ((p t).val * (1 - (p t).val) - z.val * (1 - z.val)) := by
  let V : Set ℂ := {z | (1/2 : ℝ) < z.re}
  have hOpen : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hConv : Convex ℝ V := convex_halfSpace_re_gt _
  let W (t : T) (z : ℂ) := -A t z - dslope (B t) (p t).val z / (z - (1 - (p t).val))
  have hD := continuous_moving_spectral_dslope V hOpen hConv B hBC hB p hp
  refine ⟨W,?_,?_,?_⟩
  · intro t z hz
    have hds := ((Complex.differentiableOn_dslope (hOpen.mem_nhds (p t).property)).mpr
      (hB t).differentiableOn).analyticOnNhd hOpen
    have hz' : z ∈ V := hz
    exact ((hA t z hz).neg).sub ((hds z hz').div (analyticAt_id.sub analyticAt_const)
      (other_spectral_root_outside (p t) ⟨z,hz⟩))
  · have hA' : Continuous (fun q : T × SpectralHalfPlane => A q.1 q.2.val) :=
      hAC.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        (fun q => q.2.property)
    have hp' : Continuous (fun q : T × SpectralHalfPlane => (p q.1).val) :=
      (continuous_subtype_val.comp hp).comp continuous_fst
    have hDen : Continuous (fun q : T × SpectralHalfPlane => q.2.val - (1 - (p q.1).val)) :=
      (continuous_subtype_val.comp continuous_snd).sub (continuous_const.sub hp')
    exact hA'.neg.sub (hD.div hDen (fun q => other_spectral_root_outside (p q.1) q.2))
  · intro t z hz
    have hNe : z.val ≠ (p t).val := fun h => hz (Subtype.ext h)
    dsimp only [W]
    rw [dslope_of_ne _ hNe,slope_def_field,spectral_roots_difference,div_div]

end WP.V5.Spectral.SchulzeExact
