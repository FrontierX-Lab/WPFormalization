import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Papers.WP.Proof.Local.FlowDisplacement
import Papers.WP.Proof.Local.FlowEscape

/-! A summable Poincaré series implies forward escape on compact frame windows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Topology Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

namespace WP.V5.Local.ConformalWitness.Hopf
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FrameRight
open WP.V5.Local.TupleIntegral
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicCollar

attribute [local instance] frameHaar frameRightHaar

variable {Γ : SurfaceGroup}

private def startTime (R : ℝ) (g : PSL2) : ℕ := ⌊radius g - 2 * R⌋₊

private theorem time_floor {R : ℝ} {K : Set PSL2} (hr : ∀ z ∈ K, radius z ≤ R)
    {x g : PSL2} {n : ℕ} (hx : x ∈ window K g n) : startTime R g ≤ n := by
  have h := (abs_le.mp (window_error hr hx)).2
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact Nat.floor_le_of_le (by linarith)

private theorem time_geometric (g : PSL2) (R : ℝ) (k : ℕ) :
    Real.exp (-(↑(startTime R g + k) : ℝ)) ≤
      Real.exp (2 * R + 1) * (Real.exp (-radius g) * Real.exp (-1) ^ k) := by
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp,
    Nat.cast_add, startTime]
  linarith [Nat.lt_floor_add_one (radius g - 2 * R)]

private def events (Γ : SurfaceGroup) (K : Set PSL2) (R : ℝ) (p : Deck Γ × ℕ) :=
  window K p.1 (startTime R p.1 + p.2 : ℕ)

private theorem window_total (h : Summable (fun γ : Deck Γ => Real.exp (-radius γ)))
    {K : Set PSL2} (hK : IsCompact K) (R : ℝ) :
    ∑' p : Deck Γ × ℕ, modelFrameHaar (events Γ K R p) ≠ ⊤ := by
  obtain ⟨C, hC, hc⟩ := overlap_upper hK
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-1)).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  have hh := (h.mul_of_nonneg hg (fun _ => (Real.exp_pos _).le)
    (fun _ => pow_nonneg (Real.exp_pos _).le _)).mul_left (C * Real.exp (2 * R + 1))
  have h₀ := ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hh
  refine ne_top_of_le_ne_top (h₀ ▸ ENNReal.ofReal_ne_top : _ ≠ ⊤) ?_
  refine ENNReal.tsum_le_tsum fun p => ?_
  have ht := (window_compact hK (p.1 : PSL2)
    (startTime R p.1 + p.2 : ℕ)).measure_lt_top (μ := modelFrameHaar)
  apply (ENNReal.le_ofReal_iff_toReal_le ht.ne (by positivity)).mpr
  refine (hc _ _).trans ?_
  rw [mul_assoc C]
  exact mul_le_mul_of_nonneg_left (time_geometric _ _ _) hC.le

private theorem avoid_compact (h : Summable (fun γ : Deck Γ => Real.exp (-radius γ)))
    {K : Set PSL2} (hK : IsCompact K) :
    ∀ᵐ x ∂modelFrameHaar, ∀ᶠ n : ℕ in atTop, ∀ γ : Deck Γ, x ∉ window K γ n := by
  obtain ⟨R, _, hr⟩ := radius_bound hK
  let date (p : Deck Γ × ℕ) := startTime R p.1 + p.2
  filter_upwards [ae_finite_setOfPred_mem (window_total h hK R)] with x hx
  obtain ⟨N, hn⟩ := (hx.image date).bddAbove
  filter_upwards [eventually_gt_atTop N] with n hN γ hγ
  have hv := time_floor hr hγ
  let p := (γ, n - startTime R γ)
  have he : date p = n := Nat.add_sub_of_le hv
  have hp : x ∈ events Γ K R p := by
    change x ∈ window K γ (date p)
    rw [he]
    exact hγ
  exact hN.not_ge (hn ⟨p, hp, he⟩)

theorem escape_of_summable (Γ : SurfaceGroup)
    (h : Summable (fun γ : Deck Γ => Real.exp (-dist UpperHalfPlane.I
      ((γ : PSL2) • UpperHalfPlane.I)))) (K : Set PSL2) (hK : IsCompact K) :
    ∀ᵐ x ∂modelFrameHaar, ∀ᶠ n : ℕ in atTop,
      ∀ γ : Deck Γ, (γ : PSL2)⁻¹ * x * motion n ∉ K := by
  have hh : ∀ᵐ x ∂modelFrameHaar, ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ γ : Deck Γ,
      x ∉ window (K ∪ compactCovering PSL2 j) γ n :=
    ae_all_iff.mpr fun j => avoid_compact h (hK.union (isCompact_compactCovering PSL2 j))
  filter_upwards [hh] with x hx
  obtain ⟨j, hj⟩ := exists_mem_compactCovering x
  filter_upwards [hx j] with n hn γ hv
  exact hn γ ⟨Or.inr hj, Or.inl hv⟩

/-- Convergent Poincaré series at exponent one exclude ergodicity for
the actual continuous-time Liouville flow. -/
theorem native_not_ergodic_of_summable (Γ : SurfaceGroup)
    (h : Summable (fun γ : Deck Γ => Real.exp (-dist UpperHalfPlane.I
      ((γ : PSL2) • UpperHalfPlane.I)))) : ¬nativeGeodesicFlowErgodic Γ :=
  not_ergodic_of_escape Γ (escape_of_summable Γ h)

end WP.V5.Local.ConformalWitness.Hopf
