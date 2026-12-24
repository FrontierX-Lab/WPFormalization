import Papers.WP.Proof.AlgebraicGeometry.ActualComplexCotangentSheetTransport

/-! Smooth extension of compatible cotangent coordinates by finite-cover averaging. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces


variable {g n d N : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
    (R : P.Pairs) (p : Fin n) (u : Cutoff P) (i : Index Y)


variable (U : FiniteCover P N) (c : Fin N → Model d → ℂ)
    (hc : ∀ k, ContDiffOn ℝ ∞ (c k) (P (U.piece k).target).coordinates.domain)


def average (x : Model d) : ℂ := ∑ k, sheets R p (U.normalized R k) i (c k) x

include hc in
theorem average_smooth : ContDiffOn ℝ ∞ (average R p i U c) (P i).coordinates.domain :=
  ContDiffOn.sum fun k _ => sheets_smooth R p (U.normalized R k) i (c k) (hc k)

variable {i j : Index Y} {x y : Model d}

theorem average_transport (hx : x ∈ (P i).coordinates.domain)
    (hy : y ∈ (P j).coordinates.domain) (a : P.curve i x ⟶ P.curve j y) :
    scalarOf a p * average R p i U c x = average R p j U c y := by
  rw [average,average,Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => sheets_transform R p (U.normalized R k) hx hy a (c k)

theorem average_preserves (hx : x ∈ (P i).coordinates.domain) (z : ℂ)
    (h : ∀ k, ∀ t : P.Sheets i (U.piece k).target x (U.piece k).support,
      scalarOf (P := P) t.2 p * z = c k t.1.val) :
    average R p i U c x = z := by
  have e (k : Fin N) := sheets_preserve R p (U.normalized R k) hx (c k) z (h k)
  unfold average
  simp only [e,← Finset.sum_mul,← Complex.ofReal_sum,U.partition R hx,Complex.ofReal_one,one_mul]

variable [∀ i, LocallyOfFiniteType (Y i).ground]

def averaged : OpenLineSection (markedLine R p) where
  coord i x := average R p i U c (complexify d x)
  smooth i := (average_smooth R p i U c hc).comp (complexify d).contDiff.contDiffOn
    (Set.mapsTo_preimage _ _)
  transform b x hx := by
    let z := complexify d x
    have hl := b.branch.left z hx
    have hr := b.branch.right z hx
    have h₁ := b.branch.source hx
    have h₂ := b.branch.target (b.branch.change.map_source hx)
    obtain ⟨e, he⟩ := exists_iso_of_point h₁ h₂ hl hr
    have ht : (markedLine R p).changeFrame b x = scalarOf e p :=
      ((realMarked R).changeFrame_eq p (realFrames R p) b hx).trans (factor_point h₁ h₂ e he p)
    change _ * average R p b.i U c z =
      average R p b.j U c (complexify d ((complexify d).symm (b.branch.change z)))
    rw [ht,(complexify d).apply_symm_apply]
    exact average_transport R p U c h₁ h₂ e

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
