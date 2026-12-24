import Papers.WP.Proof.Topology.ActualMarkedCoreOrientedDeck

/-! Oriented edges of the standard closed polygon in the abelianized fundamental group. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open FundamentalGroup Set
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Topology.CanonicalOrientableBoundary

open Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] {v x y z w : X}
  (r : ∀ a : X, Path v a)

def edgeClass (p : Path x y) : Abelianization (FundamentalGroup X v) :=
  Abelianization.of (fromPath (Path.Homotopic.Quotient.mk (((r x).trans p).trans (r y).symm)))

theorem edge_trans (p : Path x y) (q : Path y z) :
    edgeClass r p * edgeClass r q = edgeClass r (p.trans q) := by
  unfold edgeClass
  rw [mul_comm, ← map_mul]
  apply congrArg Abelianization.of
  change fromPath ((Path.Homotopic.Quotient.mk _).trans (Path.Homotopic.Quotient.mk _)) = _
  simp only [mk_trans, mk_symm, trans_assoc]
  rw [← trans_assoc (Path.Homotopic.Quotient.mk (r y)).symm, symm_trans, refl_trans]

theorem edge_reverse (p : Path x y) :
    edgeClass r p * edgeClass r p.symm = 1 := by
  rw [edge_trans, edgeClass, mk_trans, mk_trans, mk_symm, mk_trans, mk_symm, trans_symm,
    trans_refl, trans_symm]
  exact map_one Abelianization.of

theorem edge_homotopic {p q : Path x y} (h : p.Homotopic q) : edgeClass r p = edgeClass r q := by
  simp only [edgeClass, mk_trans, Path.Homotopic.Quotient.eq.mpr h]

theorem edge_change (p : Path x y) (q : Path z w) (h : ∀ t, p t = q t) :
    edgeClass r p = edgeClass r q := by
  have h₀ : x = z := p.source.symm.trans ((h 0).trans q.source)
  have h₁ : y = w := p.target.symm.trans ((h 1).trans q.target)
  subst z w
  rw [show p = q from Path.ext (funext h)]

theorem edge_routed (p : Path v x) (q : Path x x) :
    edgeClass r q = Abelianization.of (routedLoopClass p q) := by
  let t := fromPath (Path.Homotopic.Quotient.mk ((r x).trans p.symm))
  have h : routedLoopClass p q * t = t * routedLoopClass (r x) q := by
    unfold routedLoopClass t
    rw [FundamentalGroup.mul_def, FundamentalGroup.mul_def]
    simp only [mk_trans, mk_symm, trans_assoc]
    rw [← trans_assoc (Path.Homotopic.Quotient.mk p).symm, symm_trans, refl_trans,
      ← trans_assoc (Path.Homotopic.Quotient.mk (r x)).symm, symm_trans, refl_trans]
  have ha := congrArg Abelianization.of h
  rw [map_mul, map_mul, mul_comm] at ha
  exact (mul_left_cancel ha).symm

end WP.Topology.CanonicalOrientableBoundary
