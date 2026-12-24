import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.ProperPeriodicLift
import Papers.WP.Proof.Geometry.ActualParabolicRoot

/-! The genuine stabilizer of an exterior component bounded by a lifted cuff is cyclic. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.FGCore

open WP.External.ShortLoopStraighteningGeometry WP.Topology.PeriodicPathLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

variable (D : Subgroup SL(2, ℝ)) [DiscreteTopology D] [IsCancelSMul D ℍ]

/-- Every nonidentity element of the literal free discrete coherent deck
has infinite order, including elements with a parabolic signed frame. -/
theorem actual_deck_has_infinite_order (γ : D) (hγ : γ ≠ 1) : ¬ IsOfFinOrder γ := by
  rw [isOfFinOrder_iff_zpow_eq_one]
  rintro ⟨n,hn,hpow⟩
  rcases lt_or_eq_of_le (abs_trace_ge_two_of_mem D γ γ.property) with hh | hp
  · exact zpow_ne_one_of_hyperbolic D γ hh n hn hpow
  · obtain ⟨P,q,hform⟩ := exists_signed_unipotent_frame γ hp.symm
    let z : ℍ := UpperHalfPlane.I
    have hN (k : ℤ) : inFrame P ((γ : SL(2, ℝ)) ^ k) = inFrame P γ ^ k := by
      change P⁻¹ * ((γ : SL(2, ℝ)) ^ k) * P = (P⁻¹ * (γ : SL(2, ℝ)) * P) ^ k
      simpa [MulAut.conj_apply] using map_zpow (MulAut.conj P⁻¹) (γ : SL(2, ℝ)) k
    have hConj : P * inFrame P γ = (γ : SL(2, ℝ)) * P := by
      simp only [inFrame]
      group
    have hq : q ≠ 0 := by
      intro he
      apply hγ
      apply IsCancelSMul.eq_one_of_smul (x := P • z)
      change (γ : SL(2, ℝ)) • (P • z) = P • z
      rw [←mul_smul,←hConj,mul_smul,signed_unipotent_action _ _ hform,he,zero_vadd]
    have hA := zpow_horizontal_action (inFrame P γ) q
      (signed_unipotent_action _ _ hform) n z
    have hpow' : (γ : SL(2, ℝ)) ^ n = 1 := by
      simpa only [Subgroup.coe_zpow,Subgroup.coe_one] using congrArg Subtype.val hpow
    rw [←hN,hpow'] at hA
    have hNe : ((n : ℝ) * q) ≠ 0 := mul_ne_zero (by exact_mod_cast hn) hq
    have hRe := congrArg (fun y : ℍ => y.re) hA
    have hF : inFrame P (1 : SL(2, ℝ)) = 1 := by simp [inFrame]
    rw [hF,one_smul,UpperHalfPlane.vadd_re] at hRe
    exact hNe (by linarith)

/-- The set stabilizer of an actual exterior lift bounded by an actual
periodic simple cuff lies in the original cuff's cyclic subgroup. -/
theorem actual_cuff_exterior_stabilizer_le_zpowers
    (f : ClosedLoop (OrbitSurface D)) (hSimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection D (F t) = f.map t)
    (γ : D) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) (U : Set ℍ)
    (hBoundary : frontier U = range (wholeLift D F γ hγ)) :
    MulAction.stabilizer D U ≤ Subgroup.zpowers γ := by
  intro δ hδ
  change δ • U = U at hδ
  let H : ℍ ≃ₜ ℍ := Homeomorph.smul (δ : SL(2, ℝ))
  have hU : H '' U = U := hδ
  have hV : H '' frontier U = frontier U := by
    rw [H.image_frontier,hU]
  have h0 (t : ℝ) : wholeLift D F γ hγ t ∈ frontier U := by
    rw [hBoundary]
    exact mem_range_self t
  have hF0 : F 0 ∈ frontier U := by
    have hh := h0 0
    rwa [show (0 : ℝ) = (0 : unitInterval).val from rfl,wholeLift_on_unit D F γ hγ _] at hh
  have hh : δ • F 0 ∈ frontier U := hV ▸ mem_image_of_mem H hF0
  exact actual_wholeLift_deck_at_base_is_power D f hSimple F hF γ hγ (hBoundary ▸ hh)

/-- The true essential cuff lift is an embedded proper line without an
extra deck torsion hypothesis. -/
theorem actual_essential_cuff_lift_is_embedded
    (f : ClosedLoop (OrbitSurface D)) (hSimple : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection D (F t) = f.map t)
    (γ : D) (hNe : γ ≠ 1) (hγ : F 1 = (γ : SL(2, ℝ)) • F 0) :
    IsClosedEmbedding (wholeLift D F γ hγ) :=
  actual_simple_wholeLift_closedEmbedding D f hSimple F hF γ hγ
    (actual_deck_has_infinite_order D γ hNe)

end WP.V5.Stage1.FGCore
