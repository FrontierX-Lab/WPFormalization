import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFlowSystem

/-! Wrapped edges, and the chain of first records down to the minimum. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n : ℕ} (c : FiniteLabelledContour V n)

def z (j : Fin n) := c.label (c.vertex j)

def first (j : Fin n) : Prop := ∀ k < j, z c j < z c k

def wrapped (j : Fin n) : Prop := ∃ i, c.target j = some i ∧ i < j

theorem z_eq (i : Fin n) : c.contour.label (c.contour.corner i.val) = z c i := by
  rw [c.contour_corner_fin]
  rfl

variable {c} {i j : Fin n}

theorem target_level (h : c.target j = some i) : z c i + 1 = z c j := by
  have hh := c.contour.down_pointedLabel (c.down_edgeTarget j)
  rw [edgeTarget, h] at hh
  exact hh

theorem target_order (h : c.target j = some i) :
    (j < i ∧ c.contour.IsSuccessorCorner j.val i.val) ∨
    (i < j ∧ c.contour.IsSuccessorCorner j.val (i.val + n)) := by
  have hs := c.targetRank_spec j
  unfold target at h
  cases he : c.targetRank j with
  | none => simp [he] at h
  | some k =>
    rw [he] at hs h
    have hk : c.wrap k = i := Option.some.inj h
    have hh := c.targetRank_in_next_turn j he
    have hi : k % n = i.val := congrArg Fin.val hk
    by_cases hv : k < n
    · rw [Nat.mod_eq_of_lt hv] at hi
      exact Or.inl ⟨by omega, by rwa [← hi]⟩
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ k), Nat.mod_eq_of_lt (by omega)] at hi
      exact Or.inr ⟨by omega, by rwa [show i.val + n = k by omega]⟩

theorem target_first_wrap (h : c.target j = some i) (hi : i < j) : first c i := by
  have hs := ((target_order h).resolve_left fun hx => (not_lt_of_ge hi.le) hx.1).2
  intro k hk
  have he := hs.2.2 (k.val + n) (by omega) (by omega)
  rw [show c.contour.corner (k.val + n) = c.contour.corner k.val from
    c.contour.periodic _, z_eq, z_eq] at he
  have := target_level h
  omega

theorem target_first (hj : first c j) (h : c.target j = some i) : j < i ∧ first c i := by
  have hl := target_level h
  rcases target_order h with ⟨hi, hs⟩ | ⟨hi, _⟩
  · refine ⟨hi, ?_⟩
    intro k hk
    rcases lt_trichotomy k j with ht | rfl | ht
    · exact by have := hj k ht; omega
    · omega
    · have he := hs.2.2 k.val ht hk
      rw [z_eq, z_eq] at he
      omega
  · have := hj i hi
    omega

theorem first_unique (hi : first c i) (hj : first c j) (h : z c i = z c j) : i = j := by
  rcases lt_trichotomy i j with hl | rfl | hr
  · exact (h.not_gt (hj i hl)).elim
  · rfl
  · exact (h.not_lt (hi j hr)).elim

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
