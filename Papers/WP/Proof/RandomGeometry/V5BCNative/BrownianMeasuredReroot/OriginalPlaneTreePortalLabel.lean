import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalFence

/-! Height bounds on tested forests, in coordinates relative to the stopped level. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

variable {V : Type} {C : CyclicLabelledContour V} {a b E A T : ℕ}
  {l t r : Forest} {i : Fin 3} {x y d : ℤ} {right : Bool}
variable {u s B : ℕ} {H z L : ℤ}

def Bounds (L H x : ℤ) (t : Forest) : Prop :=
  L < floorLabel t x ∧ -H < floorLabel (dual t) (-x)

theorem Bounds.segment' (hl : Bounds L H x l) (ht : Bounds L H (offspring x i) t)
    (hr : Bounds L H x r) (right : Bool) : Bounds L H x (segment right l i t r) := by
  cases right <;> simp only [segment, side, Bool.false_eq_true, ite_false, ite_true, Bounds,
    dual_graft, graft_floor, offspring_dual, lt_min_iff] <;> unfold Bounds at * <;> tauto

theorem Bounds.lookup (h : Bounds L H x t) (hp : Piece C a b (x + d) t)
    {j : ℕ} (hj : a ≤ j) (hj' : j ≤ b) :
    L + d < C.label (C.corner j) ∧ C.label (C.corner j) < H + d := by
  have hl := hp.bottom hj hj'
  have hu := hp.ceiling hj hj'
  rw [floor_shift] at hl
  rw [show -(x + d) = -x + -d by omega, floor_shift] at hu
  unfold Bounds at h
  omega

theorem clearBranch.bounds (h : clearBranch y x t) (hl : L ≤ 0)
    (hu : 5000000 * y ≤ H) : Bounds L H x t :=
  ⟨lt_of_le_of_lt hl h.1, lt_of_le_of_lt (neg_le_neg hu) h.2⟩

theorem Plain.lower (h : Plain right y (inside (Shell.hit y) y (32 * y)) x t)
    (hy : 0 < y) (hu : 5000000 * y ≤ H) : Bounds (-(32 * y)) H x t := by
  induction h with
  | leaf ht => exact ⟨ht.2.1, lt_of_le_of_lt (by omega) ht.2.2⟩
  | node _ hl hr _ ih =>
    exact (hl.bounds (by omega) hu).segment' ih (hr.bounds (by omega) hu) _

theorem Planted.bounds (h : Planted right y (boundedScreen B s u H)
    (inside (Shell.hit y) y (32 * y)) x t) (hy : 0 < y) (hr : (u : ℤ) = 64 * y)
    (hu : 5000000 * y ≤ H) : Bounds (-(s : ℤ) - 8 * u) H x t := by
  induction h with
  | plain _ hl hv _ ih =>
    exact (hl.bounds (by omega) hu).segment' ih (hv.bounds (by omega) hu) _
  | wall _ hl hv ht =>
    have hb := ht.lower hy hu
    exact (hl.bounds (by omega) hu).segment'
      ⟨lt_of_le_of_lt (by omega) hb.1, hb.2⟩
      ⟨lt_of_le_of_lt (by omega) (screened_band hv.1).1, hv.2⟩ _

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
