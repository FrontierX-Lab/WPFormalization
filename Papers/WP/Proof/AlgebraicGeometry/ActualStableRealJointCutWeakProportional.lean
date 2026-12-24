import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakProportionalBasis

/-! Proportionality in the contracted form still kills the level flux. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge


private theorem wedge_proportional_pair (q : E →L[ℝ] ℝ) (θ : Alt d 1) (u v : E) :
    realModelOneWedge q θ ![u, v] = q u * θ ![v] - q v * θ ![u] := by
  rw [realModelOneWedge_apply, Fin.sum_univ_two]
  have h₀ : (0 : Fin 2).removeNth ![u,v] = ![v] := by funext i; fin_cases i; rfl
  have h₁ : (1 : Fin 2).removeNth ![u,v] = ![u] := by funext i; fin_cases i; rfl
  simp [h₀, h₁, sub_eq_add_neg]



theorem flux_proportional (Q A : Alt d 2) (η θ : Alt d 1) (ζ : E →L[ℝ] ℝ) (τ : E) (c : ℝ)
    (hτ : τ ≠ 0) (hζ : ζ τ = 0) (hη : η ![τ] = 0) (hθ : θ ![τ] = 0)
    (hQ : ∀ v, ζ v = 0 → Q ![τ, v] = 0)
    (hB : ∀ v, ζ v = 0 → (Q + A) ![τ, v] = c * θ ![v])
    (hc : c = 0 ∨ ∃ a : ℝ, η = a • θ) :
    flux Q A η ζ = 0 := by
  rcases hc with rfl | ⟨a,rfl⟩
  · exact flux_cancel _ _ _ _ _ hτ hζ hη hQ fun v hv => (hB v hv).trans (zero_mul _)
  have hn : ∃ i, τ i ≠ 0 := by
    by_contra! h
    exact hτ (funext h)
  obtain ⟨i,hi⟩ := hn
  let u : E →L[ℝ] ℝ := (c / τ i) • ContinuousLinearMap.proj i
  have hu : u τ = c := div_mul_cancel₀ c hi
  have hz : W 1 2 (a • θ) (realModelOneWedge u θ) = 0 := by
    rw [map_smul,_root_.smul_apply,vanish_angular,smul_zero]
  rw [← flux_sub_wedge _ _ _ _ _ hz]
  refine flux_cancel _ _ _ _ _ hτ hζ hη hQ ?_
  intro v hv
  rw [← add_sub_assoc,ContinuousAlternatingMap.sub_apply,hB v hv,
    wedge_proportional_pair,hu,hθ,mul_zero,sub_zero,sub_self]

theorem flux_span (Q A : Alt d 2) (η : Alt d 1) (U : Set (E →L[ℝ] ℝ))
    (h : ∀ ξ ∈ U, flux Q A η ξ = 0) {ζ : E →L[ℝ] ℝ} (hz : ζ ∈ Submodule.span ℝ U) :
    flux Q A η ζ = 0 := by
  induction hz using Submodule.span_induction with
  | mem ξ hξ => exact h ξ hξ
  | zero => exact flux_zero _ _ _
  | add ξ ν _ _ hξ hν =>
    have he := boundary_add Q (Q+A) η ξ ν
    simpa only [boundaryFlux,add_sub_cancel_left,hξ,hν,add_zero] using he
  | smul a ξ _ hξ => rw [flux_smul,hξ,mul_zero]

theorem boundary_span (Q B : Alt d 2) (η : Alt d 1) (U : Set (E →L[ℝ] ℝ))
    (h : ∀ ξ ∈ U, boundaryFlux Q B η ξ = 0) {ζ : E →L[ℝ] ℝ} (hz : ζ ∈ Submodule.span ℝ U) :
    boundaryFlux Q B η ζ = 0 :=
  flux_span Q (B-Q) η U h hz

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
