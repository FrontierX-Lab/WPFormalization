import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeShellPlug

/-! A symmetric bound on all labels and its behaviour under subtree
replacement. Both tails are reduced to the exact hitting law. -/

noncomputable section
set_option autoImplicit false
open Set

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def dual : Forest → Forest
  | .nil => .nil
  | .node i l r => .node (Fin.rev i) (dual l) (dual r)

theorem dual_dual (t : Forest) : dual (dual t) = t := by
  induction t with
  | nil => rfl
  | node i l r hl hr => rw [dual, dual, Fin.rev_rev, hl, hr]

theorem dual_weight (t : Forest) : treeWeight (dual t) = treeWeight t := by
  induction t with
  | nil => rfl
  | node i l r hl hr => rw [dual, node_weight, hl, hr, node_weight]

theorem dual_graft (l : Forest) (i : Fin 3) (t r : Forest) :
    dual (graft l i t r) = graft (dual l) (Fin.rev i) (dual t) (dual r) := by
  induction l with
  | nil => rfl
  | node j u v _ ih => rw [graft, dual, dual, graft, ih]

theorem offspring_dual (x : ℤ) (i : Fin 3) : offspring (-x) (Fin.rev i) = -offspring x i := by
  unfold offspring
  rw [Fin.val_rev]
  omega

theorem amount_dual (P : Forest → Prop) : amount (fun t => P (dual t)) = amount P := by
  let e := (show Function.Involutive dual from dual_dual).toPerm
  refine (tsum_congr (g := fun t => markedMass P (e t)) ?_).trans (e.tsum_eq (markedMass P))
  intro t
  change markedMass (fun t => P (dual t)) t = markedMass P (dual t)
  simp only [markedMass, dual_weight]

def within (x H : ℤ) (t : Forest) : Prop :=
  -H < floorLabel t x ∧ -H < floorLabel (dual t) (-x)

theorem within_root {x H : ℤ} {t : Forest} (ht : within x H t) : within x H .nil :=
  ⟨ht.1.trans_le (floor_le _ _), ht.2.trans_le (floor_le _ _)⟩

theorem within_graft (l : Forest) (i : Fin 3) (t r : Forest) (x H : ℤ) :
    within x H (graft l i t r) ↔
      within x H l ∧ within (offspring x i) H t ∧ within x H r := by
  unfold within
  rw [dual_graft, graft_floor, graft_floor, offspring_dual]
  simp only [lt_min_iff]
  tauto

theorem valid.within_iff {right : Bool} {x y : ℤ} {p : Frames} (hp : valid right y x p)
    (t : Forest) (H : ℤ) :
    within x H (plug p t) ↔ within x H (plug p .nil) ∧ within y H t := by
  induction p generalizing x with
  | nil =>
    rw [valid] at hp
    rw [plug, plug, hp]
    exact ⟨fun h => ⟨within_root h, h⟩, And.right⟩
  | cons a p ih =>
    obtain ⟨i, l, r⟩ := a
    rw [valid] at hp
    rw [plug, plug, within_graft, within_graft, ih hp.2.2]
    tauto

theorem amount_union {R P Q : Forest → Prop} (h : ∀ t, R t → P t ∨ Q t) :
    amount R ≤ amount P + amount Q := by
  classical
  have he : amount (fun t => P t ∨ Q t) =
      amount P + amount (fun t => Q t ∧ ¬ P t) := by
    rw [amount_disjoint (fun _ hp hh => hh.2 hp)]
    exact congrArg amount (by ext; tauto)
  refine (amount_mono h).trans (he.trans_le ?_)
  exact add_le_add_right (amount_mono fun _ ht => ht.1) _

theorem amount_outside (x H : ℤ) :
    amount (fun t => ¬within x H t) ≤ hitMass (x + H) + hitMass (-x + H) := by
  have hr := amount_dual (fun t => floorLabel t (-x) ≤ -H)
  rw [amount_hit, sub_neg_eq_add] at hr
  rw [← hr, ← sub_neg_eq_add x H, ← amount_hit x (-H)]
  apply amount_union
  intro t ht
  unfold within at ht
  exact or_iff_not_imp_left.mpr fun h => le_of_not_gt fun h' => ht ⟨lt_of_not_ge h, h'⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
