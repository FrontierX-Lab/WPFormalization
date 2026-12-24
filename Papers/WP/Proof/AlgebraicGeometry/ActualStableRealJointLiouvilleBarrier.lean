import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleLines

/-! A quadratic lower barrier bounds the first two derivatives on a real line. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

open Pieces.Moving Pieces.Moving.FibreIntegral SmoothCurves
open scoped Real
namespace Liouville



local notation "U₀" => complexAtlas hr
local notation "R₀" => comparisons hr
local notation "c₀" => complexify (WP.dimension g n)


variable {hr} {L : Fin n → ℝ} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}

local notation "J₀" => SmoothCurves.rotation (WP.dimension g n)


variable {F : ℝ → ℝ}

theorem second_at_min (hm : IsLocalMin F 0) (h : ContDiffAt ℝ ∞ F 0) :
    0 ≤ deriv (deriv F) 0 := by
  by_contra! hneg
  have h' := ((h.derivWithin (show ∞ + 1 ≤ ∞ by simp)).differentiableAt
    (by simp)).hasDerivAt
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), deriv F t < 0 := by
    filter_upwards [h'.tendsto_slope_zero_right.eventually (gt_mem_nhds hneg),
      self_mem_nhdsWithin] with t ht hp
    change (t⁻¹ : ℝ) * (deriv F (0 + t) - deriv F 0) < 0 at ht
    rw [zero_add,hm.deriv_eq_zero,sub_zero] at ht
    exact neg_of_mul_neg_right ht (inv_nonneg.mpr (le_of_lt hp))
  have hd : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F t :=
    ((h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono
      (fun _ ht => ht.differentiableAt (by simp))
  have hu : ∀ᶠ t in 𝓝 (0 : ℝ), F 0 ≤ F t := hm
  obtain ⟨ε,hε,hb⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_nhdsWithin_iff.mp he).and (hd.and hu))
  obtain ⟨b,hb₀,hbε⟩ := exists_between hε
  have hc (x) (hx : x ∈ Icc 0 b) := hb (y := x) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx.1]; exact hx.2.trans_lt hbε)
  obtain ⟨t,ht,ht'⟩ := exists_deriv_eq_slope F hb₀
    (fun x hx => (hc x hx).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (hc x ⟨hx.1.le,hx.2.le⟩).2.1.differentiableWithinAt)
  have hn := (hc t ⟨ht.1.le,ht.2.le⟩).1 ht.1
  rw [ht'] at hn
  exact (not_lt.mpr (div_nonneg (sub_nonneg.mpr (hc b ⟨hb₀.le,le_rfl⟩).2.2)
    (sub_nonneg.mpr hb₀.le))) hn

def Lower (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ᶠ t in 𝓝 (0 : ℝ), F 0 + a * t - b * t ^ 2 ≤ F t

theorem lower_jet {a b : ℝ} (h : ContDiffAt ℝ ∞ F 0) (hl : Lower F a b) :
    deriv F 0 = a ∧ -deriv (deriv F) 0 ≤ 2 * b := by
  let H := fun t => F t - a * t + b * t ^ 2
  have hm : IsLocalMin H 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), H 0 ≤ H t
    filter_upwards [hl] with t ht
    dsimp [H]
    linarith
  have hd : ContDiffAt ℝ ∞ H 0 := by unfold H; fun_prop
  have he : deriv H =ᶠ[𝓝 0] (fun t => deriv F t - a + 2 * b * t) := by
    filter_upwards [(h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with t ht
    have h₁ := (ht.differentiableAt (by simp)).hasDerivAt
    have h₂ := ((hasDerivAt_id' t).const_mul a)
    have h₃ := (((hasDerivAt_id' t).pow 2).const_mul b)
    calc
      deriv H t = _ := ((h₁.sub h₂).add h₃).deriv
      _ = _ := by ring
  have h₁ : deriv F 0 = a := by
    have ht := he.self_of_nhds
    rw [hm.deriv_eq_zero] at ht
    linarith
  have h₂ := second_at_min hm hd
  rw [he.deriv_eq] at h₂
  have ht := ((h.derivWithin (show ∞ + 1 ≤ ∞ by simp)).differentiableAt
    (by simp)).hasDerivAt
  have he₂ : deriv (fun t => deriv F t - a + 2 * b * t) 0 = deriv (deriv F) 0 + 2 * b * 1 :=
    ((ht.sub_const a).add ((hasDerivAt_id' 0).const_mul (2*b))).deriv
  rw [he₂] at h₂
  exact ⟨h₁,by linarith⟩


end Liouville

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
