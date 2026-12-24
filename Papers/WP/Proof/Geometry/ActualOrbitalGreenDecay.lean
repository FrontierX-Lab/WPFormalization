import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Papers.WP.Proof.Geometry.HyperbolicMetric
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! The exponential decay comparison of the explicit disk Green profile
and the Poincaré series on the actual group in Corollary 20.3. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.GeodesicFlow

open Set Filter WP.Geometry.HyperbolicModel

/-- The radial formula `(2π)⁻¹ log coth(r/2)` at positive distance. -/
def planarGreenRadial (r : ℝ) : ℝ :=
  Real.log ((1 + Real.exp (-r)) / (1 - Real.exp (-r))) / (2 * Real.pi)

/-- The explicit off-diagonal plane profile is uniformly comparable to
`exp (-r)` for `r ≥ log 2`. -/
theorem planarGreenRadial_exp_bounds {r : ℝ} (hr : Real.log 2 ≤ r) :
    Real.exp (-r) / (2 * Real.pi) ≤ planarGreenRadial r ∧
    planarGreenRadial r ≤ 3 * Real.exp (-r) / (2 * Real.pi) := by
  let x := Real.exp (-r)
  have hx₀ : 0 < x := Real.exp_pos _
  have hx : x ≤ 1/2 := by
    have h := Real.exp_monotone (neg_le_neg hr)
    rw [Real.exp_neg (Real.log 2),Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
    simpa only [one_div] using h
  have hp : 0 < 1 + x := by linarith
  have hm : 0 < 1 - x := by linarith
  have hp' : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
  have hLog1 := Real.log_le_sub_one_of_pos hm
  have hLog2 := Real.log_le_sub_one_of_pos hp
  have hLog3 := Real.log_le_sub_one_of_pos (inv_pos.mpr hm)
  rw [Real.log_inv] at hLog3
  have hFrac : (1-x)⁻¹ - 1 ≤ 2*x := by
    have h : (1-x)⁻¹ - 1 = x / (1-x) := by
      field_simp [hm.ne']
      ring
    rw [h]
    apply (div_le_iff₀ hm).mpr
    nlinarith [mul_nonneg hx₀.le (sub_nonneg.mpr hx)]
  have hπ : 0 < 2 * Real.pi := by positivity
  change x/(2*Real.pi) ≤ Real.log ((1+x)/(1-x))/(2*Real.pi) ∧
    Real.log ((1+x)/(1-x))/(2*Real.pi) ≤ 3*x/(2*Real.pi)
  rw [Real.log_div hp.ne' hm.ne']
  exact ⟨div_le_div_of_nonneg_right (by linarith) hπ.le,
    div_le_div_of_nonneg_right (by linarith) hπ.le⟩

/-- On the same discrete original group, the exponential Poincaré series
has the same summability for a pair of lifts as for the single base lift. -/
theorem actual_poincareTerm_summable_pair_iff (Γ : Subgroup SL(2,ℝ)) (z w : ℍ) :
    Summable (fun γ : Γ => Real.exp (-dist z ((γ : SL(2,ℝ)) • w))) ↔
      Summable (fun γ : Γ => Real.exp (-dist z ((γ : SL(2,ℝ)) • z))) := by
  have h (v u : ℍ) (γ : Γ) : Real.exp (-dist z ((γ : SL(2,ℝ)) • v)) ≤
      Real.exp (dist v u) * Real.exp (-dist z ((γ : SL(2,ℝ)) • u)) := by
    rw [←Real.exp_add]
    apply Real.exp_monotone
    have he := dist_triangle z ((γ : SL(2,ℝ)) • v) ((γ : SL(2,ℝ)) • u)
    rw [(isometry_smul ℍ (γ : SL(2,ℝ))).dist_eq] at he
    linarith
  exact ⟨fun hs => (hs.mul_left _).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (h z w),
    fun hs => (hs.mul_left _).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (h w z)⟩

/-- Off the diagonal of the same original quotient, the series of explicit
plane Green terms diverges exactly when its Poincaré series diverges.
This compares the two original terms after the quotient Green identity. -/
theorem actual_orbital_green_summable_iff_poincare (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] (z w : ℍ) (_hz : OrbitSurface.projection Γ z ≠ OrbitSurface.projection Γ w) :
    Summable (fun γ : Γ => planarGreenRadial (dist z ((γ : SL(2,ℝ)) • w))) ↔
      Summable (fun γ : Γ => Real.exp (-dist z ((γ : SL(2,ℝ)) • z))) := by
  let E (γ : Γ) := Real.exp (-dist z ((γ : SL(2,ℝ)) • w))
  let G (γ : Γ) := planarGreenRadial (dist z ((γ : SL(2,ℝ)) • w))
  have hFinite : {γ : Γ | dist z ((γ : SL(2,ℝ)) • w) ≤ Real.log 2}.Finite := by
    apply (FreeLoops.finite_bounded_deck_displacement Γ w (dist w z + Real.log 2)).subset
    intro γ hγ
    change dist w ((γ : SL(2,ℝ)) • w) ≤ _
    exact (dist_triangle w z ((γ : SL(2,ℝ)) • w)).trans (add_le_add le_rfl hγ)
  have hEv : ∀ᶠ γ : Γ in cofinite, Real.log 2 ≤ dist z ((γ : SL(2,ℝ)) • w) := by
    filter_upwards [hFinite.compl_mem_cofinite] with γ hγ
    exact le_of_lt (lt_of_not_ge hγ)
  have hπ : 0 < 2 * Real.pi := by positivity
  refine Iff.trans ?_ (actual_poincareTerm_summable_pair_iff Γ z w)
  change Summable G ↔ Summable E
  constructor
  · intro h
    apply (h.mul_left (2*Real.pi)).of_norm_bounded_eventually
    filter_upwards [hEv] with γ hγ
    have hh := (planarGreenRadial_exp_bounds hγ).1
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    change E γ ≤ (2 * Real.pi) * G γ
    rw [mul_comm]
    exact (div_le_iff₀ hπ).mp hh
  · intro h
    apply (h.mul_left (3/(2*Real.pi))).of_norm_bounded_eventually
    filter_upwards [hEv] with γ hγ
    obtain ⟨hLo,hHi⟩ := planarGreenRadial_exp_bounds hγ
    rw [Real.norm_eq_abs,abs_of_nonneg (le_trans (by positivity) hLo)]
    convert hHi using 1
    dsimp only [E]
    ring

end WP.V5.Stage1.GeodesicFlow
