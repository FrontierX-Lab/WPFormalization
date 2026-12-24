import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTurnMoves

/-! Going backwards from the reached address, stop at the last
ancestor of height twice d. This fixes one corner at which both the
descending branch and the high complementary branch are visible. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

open Visibility
variable {V : Type} {c : CyclicLabelledContour V} {E a b A : ℕ}
  {u l r : Forest} {d z x g : ℤ} {i : Fin 3} {q : Site}

theorem counted.right (h : counted d z r x g) (hx : 0 < x) (ho : openChild x g i l) :
    counted d z (.node i l r) x g := by
  classical
  obtain ⟨hu, ht⟩ := h
  refine ⟨hu, ?_⟩
  rw [tally, ite_eq_left (And.intro hx hu), ite_eq_left ho]
  omega

theorem Impact.locate (h : Impact c E a b A u x g z q) (hd : 0 < d) :
    counted d z u x g ∨ exposed d z u x := by
  classical
  induction u generalizing A x g q with
  | nil =>
    have he := h.nil
    subst x
    exact Or.inl ⟨by omega, by simp [tally, h.floor]⟩
  | node i l r hl hr =>
    rcases h.1.endpoint.level.1.eq_or_lt with rfl | hx
    · exact Or.inl ⟨by omega, by simp [tally, h.floor]⟩
    rcases h.split hx with ⟨_, ht⟩ | ⟨ho, _, ht⟩
    · rcases hl ht with hh | hh
      · exact hh.left hx
      exact Or.inr hh.left
    rcases hr ht with hh | hh
    · exact Or.inl (hh.right hx ho)
    exact Or.inr hh.right

theorem Impact.someTurn (h : Impact c E a b A u x g z q) (hd : 0 < d) (hx : 3 * d ≤ x) :
    someTurn (forkEvent d z) (2 * u.numNodes) u := by
  rcases h.locate hd with hh | hh
  · exact ((show 2 * d ≤ x by omega).not_gt hh.1).elim
  simpa only [concatRoot_nil] using hh .nil (hx.trans (roof_root .nil _))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
