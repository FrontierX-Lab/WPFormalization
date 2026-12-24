import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalChild

/-! Lifting an inner barrier to the previous vertex of the stopped line. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

variable {V : Type} {C : CyclicLabelledContour V} {a b E A T : ℕ}
  {l t r : Forest} {i : Fin 3} {x y d : ℤ} {right : Bool}
variable {p q s u B : ℕ} {H z w : ℤ} {v : Forest}

theorem Access.up (h : Access C E right d s u p q A T w)
    (hf : Fence C a b p q) (hp : a < p) (hq : q < b)
    (he : Exterior C E d (C.corner a))
    (hL : ∀ j, a ≤ j → j < p → d < C.label (C.corner j))
    (hR : ∀ j, q < j → j ≤ b → d < C.label (C.corner j)) :
    Access C E right d s u a b A T w := by
  obtain ⟨ha, ht, hb, hl, ⟨j, hj, hj', hj₀, hv⟩, hm, hn⟩ := h
  refine ⟨by omega, ht, by omega, ?_, ⟨j, by omega, by omega, hj₀, hv⟩, ?_, ?_⟩
  · intro k hk hk' hx
    by_cases hu : k < p
    · have := hL k hk hu
      omega
    by_cases hu' : q < k
    · have := hR k hu' hk'
      omega
    exact hl k (by omega) (by omega) hx
  · intro m n hm₀ hm₁ hn₀ hn₁ hmn hz
    by_cases hmp : p ≤ m
    · have h₀ := hf.1 m n hmp (by omega) (by omega) hn₁ hmn
      exact hm m n hmp hm₁ hn₀ h₀.2 hmn hz
    have hq' : q < n := by
      by_contra! hu
      exact hmp (hf.1 n m (by omega) hu hm₀ (by omega) hmn.symm).1
    rw [hf.2 m n hm₀ (by omega) hq' hn₁ hmn]
    exact he
  · intro m n hm₀ hm₁ hn₀ hn₁ hmn hz
    have h₀ := hf.1 m n (by omega) (by omega) hn₀ hn₁ hmn
    exact hn m n hm₀ hm₁ h₀.1 h₀.2 hmn hz

theorem Planted.opening (h : Planted right y (boundedScreen B s u H)
    (inside (Shell.hit y) y (32 * y)) x t)
    (hp : Piece C a b (x + d) t) (hr : Leading C E right d a b)
    (he : b ≤ E) (hy : 0 < y) (hu : (u : ℤ) = 64 * y)
    (hd : deep right z s x t) (hz : 0 ≤ z) (hzy : z ≤ y) :
    Opening C E right d s u B a b y x := by
  induction h generalizing a b with
  | wall hx hl hw ht => exact Access.wall hx hl hw ht hp hr hy hu hd hz hzy
  | @plain x l t r i hx hl hw _ ih =>
    have hx' := hx.1
    have hh : 0 < floorLabel (side right (side right l r) (side right r l)) x :=
      by cases right <;> exact hl.1
    have hs := hp.ends.2
    unfold segment at hp
    obtain ⟨p, q, h₁, h₂, h₃, hc, ho, hf, hL, hR⟩ := hp.child hr (by omega) hh
    obtain ⟨A, T, w, v, hw', hv, ha, _⟩ :=
      ih hc ho (by omega) (hd.child (by omega) hl.1)
    have h₄ := ha.1
    have h₅ := ha.2.2.1
    refine ⟨A, T, w, v, hw', hv, ha.up hf h₁ h₃ (hr.exterior (by omega) he hs) ?_ ?_,
      fun _ => ⟨by omega, by omega⟩⟩
    · intro m hm hm'
      exact hL.outside (by cases right <;> first | exact hl.1 | exact hw.1) hm (by omega)
    · intro m hm hm'
      exact hR.outside (by cases right <;> first | exact hl.1 | exact hw.1) (by omega) hm'

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
