import Math.Geometry.ProjectiveTriple
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Topology.Algebra.GroupWithZero

noncomputable section
namespace WP.Geometry.OnePointMobiusTopology

open Matrix OnePoint Filter Set
open scoped Topology

variable {K : Type*} [NormedField K] [ProperSpace K] [DecidableEq K]

/-- Inversion on the actual one-point compactification exchanges zero and infinity. -/
def reciprocal (x : OnePoint K) : OnePoint K :=
  x.elim ((0 : K) : OnePoint K) (fun z => if z = 0 then ∞ else ((z⁻¹ : K) : OnePoint K))

omit [ProperSpace K] in
@[simp] theorem reciprocal_infty : reciprocal (∞ : OnePoint K) = ((0 : K) : OnePoint K) := rfl

omit [ProperSpace K] in
@[simp] theorem reciprocal_zero : reciprocal ((0 : K) : OnePoint K) = ∞ := by
  simp [reciprocal]

omit [ProperSpace K] in
theorem reciprocal_coe (z : K) (hz : z ≠ 0) :
    reciprocal (z : OnePoint K) = ((z⁻¹ : K) : OnePoint K) := by
  simp [reciprocal, hz]

omit [ProperSpace K] in
theorem reciprocal_involutive : Function.Involutive (reciprocal (K := K)) := by
  intro x
  cases x with
  | infty => simp
  | coe z =>
    by_cases hz : z = 0
    · simp [hz]
    · rw [reciprocal_coe z hz, reciprocal_coe z⁻¹ (inv_ne_zero hz), inv_inv]

theorem continuous_reciprocal : Continuous (reciprocal (K := K)) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  cases x with
  | infty =>
    apply OnePoint.continuousAt_infty'.mpr
    have hi : Tendsto (fun z : K => ((z⁻¹ : K) : OnePoint K)) (coclosedCompact K)
        (𝓝 ((0 : K) : OnePoint K)) := by
      apply OnePoint.continuous_coe.continuousAt.tendsto.comp
      simpa only [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] using
        (Filter.tendsto_inv₀_cobounded (α := K))
    apply hi.congr'
    have hz : ∀ᶠ z : K in coclosedCompact K, z ≠ 0 := by
      rw [coclosedCompact_eq_cocompact]
      exact isCompact_singleton.compl_mem_cocompact
    filter_upwards [hz] with z hz
    exact (reciprocal_coe z hz).symm
  | coe z =>
    apply OnePoint.continuousAt_coe.mpr
    by_cases hz : z = 0
    · subst z
      rw [continuousAt_iff_punctured_nhds]
      simp only [Function.comp_apply, reciprocal_zero]
      have hi : Tendsto (fun z : K => ((z⁻¹ : K) : OnePoint K)) (𝓝[≠] (0 : K))
          (𝓝 (∞ : OnePoint K)) := by
        apply OnePoint.tendsto_coe_infty.comp
        simpa only [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact] using
          (Filter.tendsto_inv₀_nhdsNE_zero (α := K))
      apply hi.congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (reciprocal_coe z hz).symm
    · have hi : ContinuousAt (fun w : K => ((w⁻¹ : K) : OnePoint K)) z :=
        OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
      apply hi.congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hz] with w hw
      exact reciprocal_coe w hw

def reciprocalHomeomorph : OnePoint K ≃ₜ OnePoint K where
  toFun := reciprocal
  invFun := reciprocal
  left_inv := reciprocal_involutive
  right_inv := reciprocal_involutive
  continuous_toFun := continuous_reciprocal
  continuous_invFun := continuous_reciprocal

/-- The actual Möbius matrix with pole at a. -/
def poleMatrix (a : K) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -a] (by simp [Matrix.det_fin_two])

def poleHomeomorph (a : K) : OnePoint K ≃ₜ OnePoint K :=
  (Homeomorph.addLeft (-a)).onePointCongr.trans reciprocalHomeomorph

theorem poleHomeomorph_eq_action (a : K) (x : OnePoint K) :
    poleHomeomorph a x = poleMatrix a • x := by
  cases x with
  | infty =>
    change reciprocal (∞ : OnePoint K) = _
    rw [reciprocal_infty]
    simp [OnePoint.smul_infty_eq_ite, poleMatrix]
  | coe z =>
    change reciprocal ((-a + z : K) : OnePoint K) = _
    simp only [reciprocal, OnePoint.elim_some, OnePoint.smul_some_eq_ite]
    simp [poleMatrix, add_comm, one_div]

theorem continuous_pole_action (a : K) :
    Continuous (fun x : OnePoint K => poleMatrix a • x) := by
  have he : (fun x : OnePoint K => poleMatrix a • x) = poleHomeomorph a :=
    funext fun x => (poleHomeomorph_eq_action a x).symm
  rw [he]
  exact (poleHomeomorph a).continuous

omit [ProperSpace K] in
theorem pole_action_ne_infty (a : K) (x : OnePoint K) (hx : x ≠ (a : OnePoint K)) :
    poleMatrix a • x ≠ ∞ := by
  cases x with
  | infty => simp [poleMatrix, OnePoint.smul_infty_eq_ite]
  | coe z =>
    have hz : z - a ≠ 0 := sub_ne_zero.mpr (by simpa using hx)
    simp [poleMatrix, OnePoint.smul_some_eq_ite, ← sub_eq_add_neg, hz]


end WP.Geometry.OnePointMobiusTopology
