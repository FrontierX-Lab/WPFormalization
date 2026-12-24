import Papers.WP.Proof.AlgebraicGeometry.ActualSocleAffineQuotient

/-! A flat chart through a point restricts to a flat chart through its reduction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift

variable {B E : Type} [CommRing B] [CommRing E]

theorem reduction_chart (N : Ideal B) (j : B →+* E) (hj : j.Flat)
    (n : Ideal (B ⧸ N)) (q : Ideal E) (hne : q ≠ ⊤)
    (hq : n.comap (Ideal.Quotient.mk N) ≤ q.comap j) :
    ∃ (t : B ⧸ N →+* E ⧸ N.map j), t.Flat ∧
      (∀ b, t (Ideal.Quotient.mk N b) = Ideal.Quotient.mk (N.map j) (j b)) ∧
      ∃ Q : Ideal (E ⧸ N.map j), Q ≠ ⊤ ∧ n ≤ Q.comap t := by
  let H := Ideal.map_le_iff_le_comap.mp (show N.map j ≤ N.map j from le_rfl)
  let t := Ideal.quotientMap (N.map j) j H
  have h : N.map j ≤ q := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro b hb
    apply hq
    change Ideal.Quotient.mk N b ∈ n
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb]
    exact n.zero_mem
  let u := Ideal.quotientMap q (RingHom.id E) (show N.map j ≤ q.comap _ from h)
  have hc := quotient_pullback N j (Ideal.Quotient.mk (N.map j)) t rfl
    Ideal.Quotient.mk_surjective (fun _ => Ideal.Quotient.eq_zero_iff_mem)
  have hj' : Flat (sp j) := (HasRingHomProperty.Spec_iff (P := @Flat)).mpr hj
  have ht : Flat (sp t) := MorphismProperty.of_isPullback hc hj'
  refine ⟨t, (HasRingHomProperty.Spec_iff (P := @Flat)).mp ht, fun _ => rfl,
    RingHom.ker u, ?_, ?_⟩
  · let _ := Ideal.Quotient.nontrivial_iff.mpr hne
    exact RingHom.ker_ne_top _
  · intro a ha
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (show j b ∈ q from hq ha)

end WP.AlgebraicGeometry.MarkedCurves.SocleLift
