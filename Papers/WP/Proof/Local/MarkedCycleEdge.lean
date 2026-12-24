import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeUncenteredCycleLimit

/-! Uncentered path increments under circular rotation, including the wrap. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape

def CyclePair (f g : C(I, ℝ)) (a : I) : Prop :=
  f 0 = 0 ∧ g 0 = 0 ∧ f 1 = g 1 ∧
    actualArityBridgeCircularRotation f (a : ℝ) = actualArityBridgeEndpointCentered g

theorem CyclePair.edge {f g : C(I, ℝ)} {a : I} (h : CyclePair f g a)
    (t u : I) (r : ℝ) (he : (a : ℝ) + t = u + r)
    (hr : (r : AddCircle (1 : ℝ)) = 0) :
    g t = f u - f a + r * f 1 := by
  obtain ⟨hf,hg,h₁,hc⟩ := h
  have hv := DFunLike.congr_fun hc t
  change actualArityBridgePeriodic f (((a : ℝ) : AddCircle (1 : ℝ)) + (t : ℝ)) -
    actualArityBridgePeriodic f (a : ℝ) = actualArityBridgeEndpointCentered g t at hv
  rw [← AddCircle.coe_add,he,AddCircle.coe_add,hr,add_zero,
    actualArityBridgePeriodic_apply,actualArityBridgePeriodic_apply] at hv
  change f u - ((1 - (u : ℝ)) * f 0 + u * f 1) -
    (f a - ((1 - (a : ℝ)) * f 0 + a * f 1)) =
    g t - ((1 - (t : ℝ)) * g 0 + t * g 1) at hv
  rw [hf,hg,← h₁] at hv
  linarith [congrArg (fun x : ℝ => x * f 1) he]

theorem CyclePair.left {f g : C(I, ℝ)} {a : I} (h : CyclePair f g a)
    (t : I) (ht : (a : ℝ) + t ≤ 1) :
    ∃ u : I, (u : ℝ) = a + (t : ℝ) ∧ g t = f u - f a := by
  let u : I := ⟨(a : ℝ) + t,add_nonneg a.property.1 t.property.1,ht⟩
  refine ⟨u,rfl,?_⟩
  simpa only [zero_mul,add_zero] using h.edge t u 0 (by rw [add_zero]) (by simp)

theorem CyclePair.right {f g : C(I, ℝ)} {a : I} (h : CyclePair f g a)
    (t : I) (ht : 1 ≤ (a : ℝ) + t) :
    ∃ u : I, (u : ℝ) = a + (t : ℝ) - 1 ∧ g t = f u - f a + f 1 := by
  let u : I := ⟨(a : ℝ) + t - 1,sub_nonneg.mpr ht,by linarith [a.property.2,t.property.2]⟩
  refine ⟨u,rfl,?_⟩
  simpa only [one_mul] using h.edge t u 1 (sub_add_cancel _ _).symm (AddCircle.coe_period _)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
