import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVisitIndices

/-! The selected subpath contains no turn outside the window, even after changing corners. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A E a b L n P u w : ℕ}
    {low high cap x D : ℤ} {v : Forest} {H Q B M N l r : ℕ} {s t : ℕ → ℕ}

theorem Passage.enter (h : Passage A n P s t u w)
    (hp : LowCrossing C E A (A + n) P low high s t) :
    C.IsSuccessorCorner (t u) (s (u + 1)) := by
  have he := h.2.2.1.trans_lt (h.2.2.2.2 _ (Nat.lt_succ_self _) h.1).1.1
  exact (hp.2.2.2 u (h.1.trans_lt h.2.1).le).resolve_right fun hh => he.not_ge hh.1.le

theorem Passage.exit (h : Passage A n P s t u w)
    (hp : LowCrossing C E A (A + n) P low high s t) :
    C.IsSuccessorCorner (t w) (s (w + 1)) := by
  have he := (h.2.2.2.2 _ h.1 le_rfl).2.2.trans_le h.2.2.2.1
  exact (hp.2.2.2 w h.2.1).resolve_right fun hh => he.not_ge hh.1.le

theorem Passage.inside (h : Passage A n P s t u w)
    (hp : LowCrossing C E A (A + n) P low high s t) :
    Inside C A n (w - (u + 1)) (fun j => s (u + 1 + j)) (fun j => t (u + 1 + j)) := by
  have hw := h.2.1
  have hu := h.1
  constructor
  · intro j hj
    obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := h.2.2.2.2 (u + 1 + j) (by omega) (by omega)
    exact ⟨h₁.le, h₂, h₃.le, h₄, (hp.2.2.1 _ (by omega)).2.2.1⟩
  intro j hj
  exact hp.2.2.2 (u + 1 + j) (by omega)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
