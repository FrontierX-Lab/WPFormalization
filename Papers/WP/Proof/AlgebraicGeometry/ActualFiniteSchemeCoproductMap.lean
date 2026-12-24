import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Limits

/-! A finite number of actual finite scheme morphisms over one original
base gives the actual finite coproduct morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

private def finSuccCoproductIso {n : ℕ} (Y : Fin (n + 1) → Scheme.{0}) :
    (∐ Y) ≅ (Y 0 ⨿ ∐ fun j : Fin n ↦ Y j.succ) where
  hom := Sigma.desc (fun j ↦ Fin.cases
    (motive := fun i ↦ Y i ⟶ (Y 0 ⨿ ∐ fun k : Fin n ↦ Y k.succ))
    coprod.inl (fun i ↦ Sigma.ι (fun k : Fin n ↦ Y k.succ) i ≫ coprod.inr) j)
  inv := coprod.desc (Sigma.ι Y 0) (Sigma.desc fun j : Fin n ↦ Sigma.ι Y j.succ)
  hom_inv_id := by
    apply Sigma.hom_ext
    intro j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp
    · simp
  inv_hom_id := by
    apply coprod.hom_ext
    · simp
    · apply Sigma.hom_ext
      intro j
      simp

set_option maxHeartbeats 1200000 in
-- The actual finite coproduct is formed by binary finite coproduct maps over the same scheme.
/-- The actual coproduct of a nonempty finite family of finite maps
to the same original scheme is finite. -/
theorem actualFiniteSchemeCoproductMap_isFinite {X : Scheme.{0}} (n : ℕ)
    (Y : Fin (n + 1) → Scheme.{0}) (p : ∀ j, Y j ⟶ X) (hp : ∀ j, IsFinite (p j)) :
    IsFinite (Sigma.desc p) := by
  induction n with
  | zero =>
    let _ : Unique (Fin (0 + 1)) := ⟨⟨0⟩, fun j ↦ Fin.eq_zero j⟩
    let e : (∐ Y) ≅ Y 0 := coproductUniqueIso Y
    let _ : IsFinite (p 0) := hp 0
    have h : Sigma.desc p = e.hom ≫ p 0 := by
      apply Sigma.hom_ext
      intro j
      refine Fin.cases ?_ (fun i ↦ Fin.elim0 i) j
      simp [e]
    rw [h]
    infer_instance
  | succ n ih =>
    let P : Fin (n + 1) → Scheme.{0} := fun j ↦ Y j.succ
    let q : ∀ j, P j ⟶ X := fun j ↦ p j.succ
    let e := finSuccCoproductIso Y
    let _ : IsFinite (p 0) := hp 0
    let _ : IsFinite (Sigma.desc q) := ih P q fun j ↦ hp j.succ
    have h : Sigma.desc p = e.hom ≫ coprod.desc (p 0) (Sigma.desc q) := by
      apply Sigma.hom_ext
      intro j
      refine Fin.cases ?_ (fun i ↦ ?_) j
      · simp [e, finSuccCoproductIso]
      · simp [e, finSuccCoproductIso, q]
    rw [h]
    infer_instance

end WP.AlgebraicGeometry.MarkedCurves
