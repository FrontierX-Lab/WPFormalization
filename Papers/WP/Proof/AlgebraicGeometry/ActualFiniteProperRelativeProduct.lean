import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The finite relative product of proper chart ambients is proper and
retains each actual projection and common-ground lifting operation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}}

/-- A finite relative product of the given proper schemes, with its actual
projections and the lift of any compatible family of maps. -/
theorem exists_actualFiniteProperRelativeProduct (n : ℕ) (Y : Fin n → Scheme.{0})
    (p : ∀ i, Y i ⟶ S) (hp : ∀ i, IsProper (p i)) :
    ∃ (Z : Scheme.{0}) (q : Z ⟶ S) (a : ∀ i, Z ⟶ Y i),
      IsProper q ∧ (∀ i, a i ≫ p i = q) ∧
      ∀ (T : Scheme.{0}) (r : T ⟶ S) (f : ∀ i, T ⟶ Y i), (∀ i, f i ≫ p i = r) →
        ∃ m : T ⟶ Z, m ≫ q = r ∧ ∀ i, m ≫ a i = f i := by
  induction n with
  | zero =>
    exact ⟨S, 𝟙 S, fun i => i.elim0, inferInstance, fun i => i.elim0,
      fun _ r _ _ => ⟨r, Category.comp_id _, fun i => i.elim0⟩⟩
  | succ n ih =>
    obtain ⟨Z, q, a, hq, ha, hLift⟩ :=
      ih (fun i ↦ Y i.succ) (fun i ↦ p i.succ) (fun i ↦ hp i.succ)
    let q' := pullback.fst (p 0) q ≫ p 0
    let a' (i : Fin (n + 1)) : pullback (p 0) q ⟶ Y i :=
      Fin.cases (pullback.fst (p 0) q) (fun j ↦ pullback.snd (p 0) q ≫ a j) i
    have hProj (i : Fin (n + 1)) : a' i ≫ p i = q' := by
      refine Fin.cases rfl (fun j ↦ ?_) i
      change (pullback.snd (p 0) q ≫ a j) ≫ p j.succ = _
      rw [Category.assoc, ha, ← pullback.condition]
    have _ : IsProper (p 0) := hp 0
    refine ⟨_, q', a', inferInstanceAs (IsProper (pullback.fst (p 0) q ≫ p 0)),
      hProj, fun T r f hf ↦ ?_⟩
    obtain ⟨m, hm, H⟩ := hLift T r (fun j ↦ f j.succ) (fun j ↦ hf j.succ)
    let m' := pullback.lift (f 0) m ((hf 0).trans hm.symm)
    refine ⟨m', ?_, fun i ↦ ?_⟩
    · change m' ≫ pullback.fst (p 0) q ≫ p 0 = r
      rw [show m' ≫ pullback.fst (p 0) q ≫ p 0 = f 0 ≫ p 0 from
        pullback.lift_fst_assoc _ _ _ _, hf]
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact pullback.lift_fst _ _ _
      · change m' ≫ pullback.snd (p 0) q ≫ a j = f j.succ
        rw [show m' ≫ pullback.snd (p 0) q ≫ a j = m ≫ a j from
          pullback.lift_snd_assoc _ _ _ _, H]

end WP.AlgebraicGeometry.MarkedCurves
