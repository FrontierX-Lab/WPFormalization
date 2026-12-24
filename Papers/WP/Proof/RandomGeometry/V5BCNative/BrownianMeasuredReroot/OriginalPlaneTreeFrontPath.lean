import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFrontBracket

/-! Each eligible edge is ordinary or starts on the prefix or suffix side. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
open FiniteLabelledContour

variable {V : Type} {n N i j k h m l B P : ℕ} {c : FiniteLabelledContour V n}
    {C : CyclicLabelledContour V} {low mid high u : ℤ} {x y w : Option V}

def Eligible (c : FiniteLabelledContour V n) (low : ℤ) (x : Option V) : Prop :=
  x ≠ none ∧ ∀ i, vertex c i = x → first c i → low < z c i

theorem OnCost.eligible (hm : Landing c.contour 0 mid m)
    (hl : Landing c.contour 0 low l) (hd : low ≤ mid)
    (hn : ¬OnCost c.contour m w (clockVertex c.contour l) B)
    (ho : OnCost c.contour m w x 0) : Eligible c low x := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact hn ((ho.mono _).bottom hm hl hd)
  rintro i rfl hi
  exact OnCost.no_low_record hm hl hd hn ho hi

def Ordinary (C : CyclicLabelledContour V) (n : ℕ) (x y : Option V) : Prop :=
  ∃ i ≤ n, ∃ j ≤ n, clockVertex C i = x ∧ clockVertex C j = y ∧
    (C.IsSuccessorCorner i j ∨ C.IsSuccessorCorner j i)

theorem eligible_edge {d : Dart n} (h₀ : low ≤ z c (start c))
    (hx : Eligible c low (c.dartVertex d)) (hy : Eligible c low (c.dartVertex (dartFlip d))) :
    (∃ b, Side c.contour n low b (c.dartVertex d)) ∨
      Ordinary c.contour n (c.dartVertex d) (c.dartVertex (dartFlip d)) := by
  rcases d with ⟨j, b⟩
  cases ht : c.target j with
  | none =>
    have he : c.edgeTarget j = none := by simp [edgeTarget, ht]
    cases b
    · exact (hy.1 he).elim
    · exact (hx.1 he).elim
  | some i =>
    have he : c.edgeTarget j = vertex c i := by simp [edgeTarget, ht, vertex]
    have hi : clockVertex c.contour i.val = vertex c i := by
      rw [clockVertex, c.contour_corner_fin]
      rfl
    have hj : clockVertex c.contour j.val = vertex c j := by
      rw [clockVertex, c.contour_corner_fin]
      rfl
    rcases target_order ht with ⟨_, hs⟩ | ⟨hw, _⟩
    · right
      cases b
      · exact ⟨_, j.isLt.le, _, i.isLt.le, hj, hi.trans he.symm, Or.inl hs⟩
      · exact ⟨_, i.isLt.le, _, j.isLt.le, hi.trans he.symm, hj, Or.inr hs⟩
    left
    have hf := target_first_wrap ht hw
    cases b
    · have h := hy.2 i he.symm hf
      have := target_level ht
      exact ⟨true, wrapped_side (j := j) ht hw (by omega) h₀⟩
    · have h := hx.2 i he.symm hf
      change ∃ b, Side c.contour n low b (c.edgeTarget j)
      rw [he]
      exact ⟨false, first_side hf h.le⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Flux
