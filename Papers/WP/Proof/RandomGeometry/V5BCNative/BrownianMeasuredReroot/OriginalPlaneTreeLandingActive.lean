import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeLandingStrip

/-! Build the portion of the stopped spine that contains a selected
branch. Subtrees beyond the stopping level remain arbitrary. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

def strip (y x : ℤ) : Prop := y < x ∧ x < 4000000 * y

def shelf (y x : ℤ) : Prop := 2999999 * y < x ∧ x < 3000001 * y

inductive Plain (right : Bool) (y : ℤ) (P : Forest → Prop) : ℤ → Forest → Prop
  | leaf {t : Forest} (ht : P t) : Plain right y P y t
  | node {x : ℤ} {l t r : Forest} {i : Fin 3}
      (hx : strip y x) (hl : clearBranch y x l) (hr : clearBranch y x r)
      (ht : Plain right y P (offspring x i) t) : Plain right y P x (segment right l i t r)

inductive Planted (right : Bool) (y : ℤ) (W : ℤ → Forest → Prop) (P : Forest → Prop) :
    ℤ → Forest → Prop
  | plain {x : ℤ} {l t r : Forest} {i : Fin 3}
      (hx : strip y x) (hl : clearBranch y x l) (hr : clearBranch y x r)
      (ht : Planted right y W P (offspring x i) t) :
      Planted right y W P x (segment right l i t r)
  | wall {x : ℤ} {l t r : Forest} {i : Fin 3}
      (hx : shelf y x) (hl : clearBranch y x l) (hr : W x r)
      (ht : Plain right y P (offspring x i) t) : Planted right y W P x (segment right l i t r)

variable {x y : ℤ} {right : Bool} {W : ℤ → Forest → Prop}
  {P Q : Forest → Prop} {t : Forest}

theorem shelf.strip (h : shelf y x) : strip y x := by
  unfold shelf at h
  unfold Shell.strip
  omega

theorem Plain.mono (h : Plain right y P x t) (hp : ∀ t, P t → Q t) : Plain right y Q x t := by
  induction h with
  | leaf ht => exact .leaf (hp _ ht)
  | node hx hl hr _ ih => exact .node hx hl hr ih

theorem Planted.mono (h : Planted right y W P x t) (hp : ∀ t, P t → Q t) :
    Planted right y W Q x t := by
  induction h with
  | plain hx hl hr _ ih => exact .plain hx hl hr ih
  | wall hx hl hr ht => exact .wall hx hl hr (ht.mono hp)

theorem Plain.extend (h : Plain right y P x t) : extension right y x P t := by
  induction h with
  | leaf ht => exact ⟨[], _, rfl, ht, rfl⟩
  | node hx hl _ _ ih => exact segment_extension _ hx.1 hl.1 _ ih

theorem Planted.extend (h : Planted right y W P x t) : extension right y x P t := by
  induction h with
  | plain hx hl _ _ ih => exact segment_extension _ hx.1 hl.1 _ ih
  | wall hx hl _ ht => exact segment_extension _ hx.strip.1 hl.1 _ ht.extend

theorem Plain.hit (h : Plain right y P x t) (hp : ∀ t, P t → hit y t) : hit x t :=
  extension_hit hp h.extend

theorem Planted.hit (h : Planted right y W P x t) (hp : ∀ t, P t → hit y t) : hit x t :=
  extension_hit hp h.extend

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
