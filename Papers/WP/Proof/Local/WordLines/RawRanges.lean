import Papers.WP.Proof.Local.WordMinimum.Graph
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.WordLines
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WordMinimum
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicModel.Axial

/-- Actual upstairs axis ranges for a conjugate element differ by that
actual deck translation, before taking any quotient or forgetting a base. -/
theorem axis_range_of_conjugate (Delta : Subgroup SL(2,ℝ))
    (g k c : Delta) (a b : ℝ → ℍ) (ha : Isometry a) (hb : Isometry b)
    (P Q : ℝ) (hP : 0<P) (hQ : 0<Q)
    (hga : ∀ t, (g : SL(2,ℝ)) • a t=a (t+P))
    (hkb : ∀ t, (k : SL(2,ℝ)) • b t=b (t+Q))
    (hconj : k=c*g*c⁻¹) :
    range b = (fun z : ℍ => c • z) '' range a := by
  have hc : (k : SL(2,ℝ))=(c : SL(2,ℝ))*(g : SL(2,ℝ))*(c : SL(2,ℝ))⁻¹ :=
    congrArg Subtype.val hconj
  have hk := AxisClassification.hyperbolic_of_positive_axis k b hb Q hQ hkb
  have hca : Isometry (fun t => (c : SL(2,ℝ)) • a t) := (isometry_smul ℍ _).comp ha
  have ht (t : ℝ) : (k : SL(2,ℝ)) • ((c : SL(2,ℝ)) • a t)=
      (c : SL(2,ℝ)) • a (t+P) := by
    rw [hc,mul_smul,mul_smul,inv_smul_smul,hga]
  have hr := (Uniqueness.range_axis_eq k hk b hb Q hQ hkb).trans
    (Uniqueness.range_axis_eq k hk _ hca P hP ht).symm
  exact hr.trans (range_comp (fun z : ℍ => c • z) a)

/-- Unoriented primitive-conjugacy preserves the ENTIRE family of actual
upstairs lines, not only individual projected traces. -/
theorem raw_axis_range_deck_translate (Delta : Subgroup SL(2,ℝ)) [IsCancelSMul Delta ℍ]
    (u v : PrimitiveAxis (DeckGroup Delta) univ) (hrel : conjugateOrInverse u.deck v.deck) :
    ∃ c : Delta, range v.axis=(fun z : ℍ => c • z) '' range u.axis := by
  let g := (deckEquiv Delta).symm u.deck
  let k := (deckEquiv Delta).symm v.deck
  have hga (t : ℝ) : (g : SL(2,ℝ)) • u.axis t=u.axis (t+u.period) := by
    have ht := u.translates t
    rw [show u.deck=deckEquiv Delta g from ((deckEquiv Delta).apply_symm_apply u.deck).symm,
      deckEquiv_apply] at ht
    exact ht
  have hkb (t : ℝ) : (k : SL(2,ℝ)) • v.axis t=v.axis (t+v.period) := by
    have ht := v.translates t
    rw [show v.deck=deckEquiv Delta k from ((deckEquiv Delta).apply_symm_apply v.deck).symm,
      deckEquiv_apply] at ht
    exact ht
  obtain ⟨d,hd | hd⟩ := hrel
  · let c := (deckEquiv Delta).symm d
    have he : k=c*g*c⁻¹ := by
      simpa only [k,c,g,map_mul,map_inv] using congrArg (deckEquiv Delta).symm hd
    exact ⟨c,axis_range_of_conjugate Delta g k c u.axis v.axis u.isometry v.isometry
      u.period v.period u.period_pos v.period_pos hga hkb he⟩
  · let c := (deckEquiv Delta).symm d
    have he : k=c*g⁻¹*c⁻¹ := by
      simpa only [k,c,g,map_mul,map_inv] using congrArg (deckEquiv Delta).symm hd
    have hrev : Isometry (fun t : ℝ => u.axis (-t)) :=
      u.isometry.comp (Isometry.of_dist_eq (fun s t => by simp only [dist_neg_neg]))
    have hr := axis_range_of_conjugate Delta g⁻¹ k c (fun t => u.axis (-t)) v.axis hrev v.isometry
      u.period v.period u.period_pos v.period_pos
      (Uniqueness.inverse_axis_translates g u.axis u.period hga) hkb he
    exact ⟨c,by simpa only [Uniqueness.Quotient.range_reverse] using hr⟩

end WP.V5.Local.WordLines
