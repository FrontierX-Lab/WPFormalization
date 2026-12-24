import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftSlice

/-! The unrestricted marking integral on a fibre is its child event mass times length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

variable {S : Fixed} {i j : Fin S.n} {w : S.Words} {R : ℝ}
variable (hi : S.L i = 0) (hj : S.L j = 0) (h : Ends S i j w) (hR : R ≤ ShortExit.bound)

open MulAction

local notation "H" => stabilizer S.G w

variable {Z : Fin 1 → Fixed} {x : PositiveLengths 1} {p : twists Z 1 → S.X}
variable (e : (Z 0).Words → S.Words) (B : Tests (Z 0))
variable (K : Leading.Fixed.Cutting (S := S) (MulAction.stabilizer S.G w) Z x p)
    (he : ∀ u v, lengths (p u) (e v) = lengths (u.2 0) v)

include hi hj h hR K he in
theorem slice_mass (hB : Invariant B) (hm : MeasurableSet B)
    (hp : Measurable p) (hr : ∀ u, lengths (p u) w = x.val 0) :
    (∫⁻ u, gate w R (graft w R e B) (p u) * (word_subgroup_weight w).choose (p u)
      ∂input Z 1) =
      (Ioo 0 R).indicator (fun s => (Z 0).ν (event B) * ENNReal.ofReal s) (x.val 0) := by
  by_cases hx : x.val 0 ∈ Ioo 0 R
  · rw [indicator_of_mem hx,← lintegral_indicator_one (event_meas hm)]
    let b := (event B).indicator (1 : (Z 0).Q → ℝ≥0∞)
    let f := (word_subgroup_weight w).choose
    have hf : Measurable f := (word_subgroup_weight w).choose_spec.1
    have hg := measurable_gate w R (measurable_graft w R e hm)
    refine twist_test Z x K.offset _ ((hg.mul hf).comp hp)
      b (measurable_const.indicator (event_meas hm)) ?_
    intro t y
    let E := Equiv.ofBijective K.index ⟨K.index_injective,K.index_surjective h.free⟩
    let v := p (t,y)
    have ht : (∑' a : (H), f (a • v)) = 1 := (word_subgroup_weight w).choose_spec.2 _
    rw [← E.tsum_eq,ENNReal.tsum_prod'] at ht
    simp only [comp_apply,Pi.mul_apply,K.index_action]
    have hs (a : H) : gate w R (graft w R e B) (a • v) = b ((Z 0).proj (y 0)) := by
      have heq : S.proj (a • v) = S.proj v := ((S.orbit _ _).mpr ⟨a.val,rfl⟩).symm
      rw [gate,heq,read_fixed]
      exact gate_child hi hj h hR e B K he hB hx hr (t,y)
    unfold v at hs
    simp only [hs,ENNReal.tsum_mul_left]
    exact congrArg (b ((Z 0).proj (y 0)) * ·) ht |>.trans (mul_one _)
  have hz (u) : gate w R (graft w R e B) (p u) = 0 := by
    have hv : lengths (p u) w ∉ Ioo 0 R := by rwa [hr u]
    exact mul_eq_zero_of_left (indicator_of_notMem hv _) _
  simp only [hz,zero_mul,lintegral_zero,indicator_of_notMem hx]

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
