import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwitchCost

/-! An exterior bound on the starting side suffices for a one-sided detour. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

open Visibility

variable {U : Type} {C : CyclicLabelledContour U} {A E a b L n P u w : ℕ}
    {low high cap x D : ℤ} {v : Forest} {H Q B M N l r : ℕ} {s t : ℕ → ℕ}

def Via (C : CyclicLabelledContour U) (i j k d : ℕ) : Prop :=
  C.successorGraph.dist (some (C.corner i)) (some (C.corner j)) +
    C.successorGraph.dist (some (C.corner j)) (some (C.corner k)) ≤ d

theorem Passage.one_sided (g : Passage A (2 * v.numNodes) P s t u w)
    (h : ReverseTree H Q B D v)
    (ht : Tracks C A (sites v x)) (hu : Reads C A (sites v x))
    (hc : C.successorGraph.Connected)
    (hq : 0 < Q) (hQ : 2 * Q ≤ H) (hd : 2 * (H : ℤ) ≤ D)
    (hl : Landing C A (floorLabel v x - 1 + Q) l)
    (hr : Landing C (A + 2 * v.numNodes) (floorLabel v x - 1 + Q) r)
    (hp : LowCrossing C E A (A + 2 * v.numNodes) P low high s t)
    (hh : high ≤ floorLabel v x - 1 + H) :
    (floorLabel v x + Q ≤ C.label (C.corner (t u)) →
      Via C (s (u + 1)) l (s (w + 1)) (w - u + B)) ∧
    (floorLabel v x - 1 + 2 * Q ≤ C.label (C.corner (s (w + 1))) →
      Via C (s (u + 1)) r (s (w + 1)) (w - u + B)) := by
  have hg := g.1
  have hf := g.2.1
  have h₁ := g.enter hp
  have h₂ := g.exit hp
  have h₃ := (g.2.2.2.2 (u + 1) (Nat.lt_succ_self _) hg).1
  have h₄ := (g.2.2.2.2 _ hg le_rfl).2
  have h₅ := ht.floor h₃.1.le h₃.2.le
  have h₆ := ht.floor h₄.1.le h₄.2.le
  have h₇ := (hp.2.2.1 (u + 1) (by omega)).2.2.2.2
  have h₈ := (hp.2.2.1 (w + 1) (by omega)).2.2.2.2
  have hz := h₁.2.1
  have hy := h₂.2.1
  let M := (C.label (C.corner (s (u + 1))) - floorLabel v x + 1).toNat
  let N := (C.label (C.corner (s (w + 1))) - floorLabel v x + 1).toNat
  have hem : C.label (C.corner (s (u + 1))) = floorLabel v x - 1 + M := by unfold M; omega
  have hen : C.label (C.corner (s (w + 1))) = floorLabel v x - 1 + N := by unfold N; omega
  have hm := incident_landing g.2.2.1 h₃.1.le h₁
  have hn := incident_landing h₄.2.le g.2.2.2.1 h₂
  rw [hem] at hm
  rw [hen] at hn
  have hs : C.IsSuccessorCorner (t (u + 1 + (w - (u + 1)))) (s (w + 1)) := by
    rwa [Nat.add_sub_of_le hg]
  have he := h.one_sided ht hu hc hq hQ hd hl hr (g.inside hp) hm hn hs (by omega) (by omega)
  rw [Nat.add_zero, show w - (u + 1) + 1 = w - u by omega] at he
  unfold Via
  constructor
  · intro h'
    have hM : Q ≤ M := by omega
    have hl' := hm.dist hl
    rw [add_sub_add_left_eq_sub, abs_of_nonneg (by omega)] at hl'
    have := he.1 hM
    omega
  intro h'
  have hN : 2 * Q ≤ N := by omega
  have hr' := hr.dist hn
  rw [add_sub_add_left_eq_sub, abs_of_nonpos (by omega)] at hr'
  have := he.2 hN
  omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
