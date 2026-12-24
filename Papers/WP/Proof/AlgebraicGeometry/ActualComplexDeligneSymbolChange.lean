import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneMovingComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneHermitian

/-! The actual determinant coefficient on an étale sheet in moving symbols. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

variable {g n d u v : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {k : DetFrames P}
    {i j : Index Y} {x y : Model d}

abbrev Frames (k : DetFrames P) (i : Index Y) (x : Model d) (u v : ℕ) :=
  Data ((k i).read ((P i).coordinates.point x)) u v

variable {p : Frames k i x u v} {q : Frames k j y u v}
    (a : P.curve i x ⟶ P.curve j y)

theorem scalar (h : Symbol.Comparison p q (asFamilyIso a)) :
    detScalar a k = ((q.adjust / p.adjust * h.ratio : ℂˣ) : ℂ) :=
  congrArg Units.val h.value

/-- Compare on any point of the actual étale relation, without requiring a common
choice of meromorphic sections on source and target. -/
theorem point (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    {w : Point (R i j).W} (ha : (P.comparisonOfIso hx hy a).Factors (R i j).span w)
    (h : Symbol.Comparison p q (asFamilyIso a)) :
    detFactor R k i j w = ((q.adjust / p.adjust * h.ratio : ℂˣ) : ℂ) := by
  rw [detFactor_point hx hy a k ha, scalar a h]

theorem arrow (b : Arrow R) (hx : x ∈ (diagram R).overlap b)
    (p : Frames k b.i x u v) (q : Frames k b.j ((diagram R).arrow b x) u v)
    (h : ∀ e : P.curve b.i x ⟶ P.curve b.j ((diagram R).arrow b x),
      Symbol.Comparison p q (asFamilyIso e)) :
    ∃ e : P.curve b.i x ⟶ P.curve b.j ((diagram R).arrow b x),
      (detLine R k).changeFrame b x =
        ((q.adjust / p.adjust * (h e).ratio : ℂˣ) : ℂ) := by
  have hl := b.branch.left x hx
  have hr := b.branch.right x hx
  have h₁ := b.branch.source hx
  have h₂ := b.branch.target (b.branch.change.map_source hx)
  obtain ⟨e, he⟩ := exists_iso_of_point h₁ h₂ hl hr
  exact ⟨e, point e h₁ h₂ he (h e)⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
