import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakLevel

/-! A common null direction along the level set annihilates its boundary flux. -/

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


theorem shear_zero (τ : E) (hτ : τ ≠ 0) : ∃ u : E →L[ℝ] ℝ, (shift u τ).det = 0 := by
  have hn : ∃ i, τ i ≠ 0 := by
    by_contra! h
    exact hτ (funext h)
  obtain ⟨i, hi⟩ := hn
  let u : E →L[ℝ] ℝ := -(τ i)⁻¹ • ContinuousLinearMap.proj i
  have hu : u τ = -1 := by
    change -(τ i)⁻¹ * τ i = _
    rw [neg_mul, inv_mul_cancel₀ hi]
  refine ⟨u, LinearMap.det_eq_zero_iff_ker_ne_bot.mpr ?_⟩
  intro he
  have ht : τ ∈ LinearMap.ker (shift u τ).toLinearMap := by
    change τ + u τ • τ = 0
    rw [hu, neg_one_smul, add_neg_cancel]
  rw [he, Submodule.mem_bot] at ht
  exact hτ ht

open ComplexEtale.Collision

theorem top_zero (F : Alt d (2 * d)) (L : E →L[ℝ] E)
    (hL : L.det = 0) (hF : F.compContinuousLinearMap L = F) :
    F (Pi.basisFun ℝ (Fin (2 * d))) = 0 := by
  let b := Pi.basisFun ℝ (Fin (2 * d))
  rw [← hF]
  change F (L.toLinearMap ∘ b) = 0
  have h : FibreCharts.orientation d (L.toLinearMap ∘ b) = L.det := by
    change b.det (L.toLinearMap ∘ b) = _
    rw [Module.Basis.det_comp, Module.Basis.det_self, mul_one]
  conv_lhs => rw [FibreCharts.top_tensor F]
  rw [ContinuousAlternatingMap.smul_apply, h, hL, smul_zero]

theorem flux_cancel (Q A : Alt d 2) (η : Alt d 1) (ζ : E →L[ℝ] ℝ) (τ : E)
    (hτ : τ ≠ 0) (hζ : ζ τ = 0) (hη : η ![τ] = 0)
    (hQ : ∀ v, ζ v = 0 → Q ![τ, v] = 0)
    (hB : ∀ v, ζ v = 0 → (Q + A) ![τ, v] = 0) :
    flux Q A η ζ = 0 := by
  have hA (v) (hv : ζ v = 0) : A ![τ, v] = 0 := by
    simpa only [ContinuousAlternatingMap.add_apply, hQ v hv, zero_add] using hB v hv
  obtain ⟨u, hu⟩ := shear_zero τ hτ
  cases d with
  | zero => rfl
  | succ d =>
    have he := shift_invariant u ζ τ Q A η hζ hη hQ hA d
    have hv := top_zero (d := d + 1) _ _ hu he
    rw [flux_succ]
    exact (congrArg (fun x : ℝ => x / (d + 1).factorial) hv).trans (zero_div _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
