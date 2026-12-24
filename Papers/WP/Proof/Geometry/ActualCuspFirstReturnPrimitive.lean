import Papers.WP.Proof.Geometry.ActualCuspPowerCrossing
import Papers.WP.Proof.Geometry.ActualHiddenReturnIntervals

/-! The two simple-arc cuffs are primitive actual deck words. Neither
a hyperbolic nor a parabolic word can be a proper power. In the
hyperbolic case its primitive physical traversal is embedded. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Set HyperbolicModel HyperbolicModel.Axial HyperbolicModel.FreeLoops
open HyperbolicModel.Axial.Classification
open HyperbolicCusps HyperbolicMargulis HyperbolicModel.Axial.AxisClassification
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (γ : Γ) (hγ : γ ∈ primitiveParabolics Γ)
  (hu : inFrame 1 γ = unipotent 1 ∨ inFrame 1 γ = -unipotent 1)

include hγ hu in
theorem activeReturn_primitive (a : ActiveReturns Γ) (b : Γ) (n : ℕ) (hn : 2 ≤ n) :
    b ^ n ≠ a.val := by
  intro he
  have h := activeWord_pole_injective Γ γ hγ hu a
  have hc : ((b : SL(2, ℝ)) ^ n) 1 0 ≠ 0 := by
    have ha := activeWord_lower_left Γ a
    rwa [← he, Subgroup.coe_pow] at ha
  have hb : (b : SL(2, ℝ)) 1 0 ≠ 0 := fun h₀ => hc (upper_powers_upper b h₀ n)
  have hcross : crosses (b : SL(2, ℝ)) (returnPole a.val) := by
    refine ⟨hb, ?_⟩
    change realCuspProduct (a.val : SL(2, ℝ)) (b : SL(2, ℝ)) ∈ Ioo (0 : ℝ) 1
    rw [← he, Subgroup.coe_pow]
    exact power_crosses_return_pole b (abs_trace_ge_two_of_mem Γ b b.property) n hn hc
  obtain ⟨z, hz, hbz⟩ := crosses_intersection hcross
  have hfix : b • z = z := h b b.property z hz hbz
  have h₁ : b = 1 := IsCancelSMul.eq_one_of_smul hfix
  exact hb (by simp [h₁])

include hγ hu in
theorem activeReturn_realized (a : ActiveReturns Γ) :
    ∃ (x : ℝ) (z : ℍ), firstVerticalReturn Γ x z ∧
      (a.val⁻¹ • z).re = x ∧ z.im < (a.val⁻¹ • z).im := by
  obtain ⟨x, hx, hm⟩ := a.property
  obtain ⟨z, hz, hz', hi, hval⟩ := realization Γ a.val x hx
  have hf : firstVerticalReturn Γ x (a.val • z) := by
    refine ⟨⟨hz', a.val⁻¹, by rwa [inv_smul_smul], by rwa [inv_smul_smul]⟩, ?_⟩
    intro y hy
    obtain ⟨hy, b, hy', hb⟩ := hy
    have hc := (unitCusp_shift_bound Γ γ hγ hu (b • y) b⁻¹
      (by rw [inv_smul_smul]; exact hb.ne)).2
    have hm' := hm b⁻¹
    have he : (b⁻¹ • b • y).re = (b • y).re := by rw [inv_smul_smul, hy, hy']
    have hi' : (b⁻¹ • b • y).im < (b • y).im := by rwa [inv_smul_smul]
    have h := lowerHeight_eq hc (abs_diagonal_ge Γ _) (b • y) he hi'
    change lowerHeight (b⁻¹ : Γ) (b • y).re = (b⁻¹ • b • y).im at h
    rw [hy', inv_smul_smul] at h
    rwa [h, hval] at hm'
  exact ⟨x, a.val • z, hf, by rwa [inv_smul_smul], by rwa [inv_smul_smul]⟩

include hγ hu in
theorem activeReturn_axis_simple (a : ActiveReturns Γ)
    (ht : 2 < |Matrix.trace (a.val : SL(2, ℝ)).val|) :
    InjOn (OrbitSurface.projection Γ ∘ hyperbolicAxis a.val ht)
      (Ico 0 (translationLength (a.val : SL(2, ℝ)))) := by
  obtain ⟨x, z, hz, hx, hi⟩ := activeReturn_realized Γ γ hγ hu a
  obtain ⟨b, _, hb, hbi, hs⟩ := firstVerticalReturn_simple_geodesic_or_parabolic Γ hz
  have he : b⁻¹ • z = a.val⁻¹ • z := upperRay_injective Γ hz ⟨hb, hbi⟩ ⟨hx, hi⟩
    (by rw [OrbitSurface.projection_smul, OrbitSurface.projection_smul])
  have hba : b = a.val := inv_injective (IsCancelSMul.right_cancel b⁻¹ a.val⁻¹ z he)
  subst b
  obtain ⟨_, _, hs⟩ := hs.resolve_left ht.ne'
  exact hs

include hγ hu in
theorem activeReturn_simple_cuff (a : ActiveReturns Γ) :
    a.val ∈ primitiveParabolics Γ ∨
      ∃ ht : 2 < |Matrix.trace (a.val : SL(2, ℝ)).val|,
        (∀ b : Γ, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ a.val) ∧
        InjOn (OrbitSurface.projection Γ ∘ hyperbolicAxis a.val ht)
          (Ico 0 (translationLength (a.val : SL(2, ℝ)))) := by
  have ha := activeReturn_primitive Γ γ hγ hu a
  rcases (abs_trace_ge_two_of_mem Γ a.val a.val.property).eq_or_lt with ht | ht
  · left
    exact ⟨fun hz => activeWord_lower_left Γ a (by simp [hz]), ht.symm, ha⟩
  exact Or.inr ⟨ht, ha, activeReturn_axis_simple Γ γ hγ hu a ht⟩

end WP.Geometry.HyperbolicGaps
