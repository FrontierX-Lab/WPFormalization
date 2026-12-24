import Papers.WP.Proof.AlgebraicGeometry.ActualValuedRationalCut

/-! The product ideal of two transverse sections in a fibre product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.IdealSheafData

namespace WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach

private theorem pushout_generated {A B C D : CommRingCat.{0}} {f : A ⟶ B} {g : A ⟶ C}
    {p : B ⟶ D} {q : C ⟶ D} (H : IsPushout f g p q)
    (V : Subring D) (hp : ∀ r, p r ∈ V) (hq : ∀ r, q r ∈ V) (r : D) : r ∈ V := by
  let j : CommRingCat.of V ⟶ D := CommRingCat.ofHom V.subtype
  let a : B ⟶ CommRingCat.of V := CommRingCat.ofHom (p.hom.codRestrict V hp)
  let b : C ⟶ CommRingCat.of V := CommRingCat.ofHom (q.hom.codRestrict V hq)
  have h : f ≫ a = g ≫ b := by
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => Subtype.ext (ConcreteCategory.congr_hom H.w x)
  have he : H.desc a b h ≫ j = 𝟙 D := by
    apply H.hom_ext
    · rw [← Category.assoc, H.inl_desc, Category.comp_id]
      rfl
    · rw [← Category.assoc, H.inr_desc, Category.comp_id]
      rfl
  have hr : j (H.desc a b h r) = r := ConcreteCategory.congr_hom he r
  exact hr ▸ (show j (H.desc a b h r) ∈ V from (H.desc a b h r).property)

/-- Inclusion-exclusion for the two commuting retractions on an affine rectangle. -/
theorem transverse {A B C D : CommRingCat.{0}} {f : A ⟶ B} {g : A ⟶ C}
    {p : B ⟶ D} {q : C ⟶ D} (H : IsPushout f g p q)
    (P Q : D →+* D) (hP : ∀ x, P (P x) = P x) (hQ : ∀ x, Q (Q x) = Q x)
    (hc : ∀ x, P (Q x) = Q (P x)) (hp : ∀ x, P (p x) = p x) (hq : ∀ x, Q (q x) = q x) :
    RingHom.ker P ⊓ RingHom.ker Q = RingHom.ker P * RingHom.ker Q := by
  let I := RingHom.ker P * RingHom.ker Q
  let d (x : D) := x - P x - Q x + P (Q x)
  have hmul (x y) (hx : d x ∈ I) (hy : d y ∈ I) : d (x*y) ∈ I := by
    have h1 : (y - P y) * (P x - P (Q x)) ∈ I :=
      Ideal.mul_mem_mul (by simp [RingHom.mem_ker, hP])
        (by simp only [RingHom.mem_ker, map_sub, ← hc, hQ, sub_self])
    have h2 : (Q x - P (Q x)) * (y - Q y) ∈ I :=
      Ideal.mul_mem_mul (by simp [RingHom.mem_ker, hP]) (by simp [RingHom.mem_ker, hQ])
    rw [show d (x*y) = y * d x + P (Q x) * d y +
        (y - P y) * (P x - P (Q x)) + (Q x - P (Q x)) * (y - Q y) by
          simp only [d, map_mul]; ring]
    exact I.add_mem (I.add_mem (I.add_mem (I.mul_mem_left _ hx) (I.mul_mem_left _ hy)) h1) h2
  let V : Subring D := {
    carrier := {x | d x ∈ I}
    zero_mem' := by simp [d]
    one_mem' := by simp [d]
    add_mem' := by
      intro x y hx hy
      change d (x+y) ∈ I
      rw [show d (x+y) = d x + d y by simp only [d, map_add]; ring]
      exact I.add_mem hx hy
    neg_mem' := by
      intro x hx
      change d (-x) ∈ I
      rw [show d (-x) = - d x by simp only [d, map_neg]; ring]
      exact I.neg_mem hx
    mul_mem' := fun {x y} => hmul x y }
  apply le_antisymm _ Ideal.mul_le_inf
  intro x hx
  have hm : d x ∈ I := pushout_generated H V
    (fun r => by change d (p r) ∈ I; simp [d, hc, hp])
    (fun r => by change d (q r) ∈ I; simp [d, hq]) x
  have px : P x = 0 := hx.1
  have qx : Q x = 0 := hx.2
  simpa only [d, px, qx, map_zero, sub_zero, add_zero] using hm

end WP.AlgebraicGeometry.MarkedCurves.SepTree.Attach
