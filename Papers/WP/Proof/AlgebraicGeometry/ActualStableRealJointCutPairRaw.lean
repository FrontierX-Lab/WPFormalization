import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! Truncated pair moments on labelled moduli from actual product holonomy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier

variable {G : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem G.val n} {L : Fin n → ℝ}

def pairValues (i j : Fin n) (ρ : BorderedWP.MarkedRepresentation P L) : Set ℝ :=
  insert 1 {s | ∃ a b : Deck G.val, pslConjugateOrInverse (P.generator i) a ∧
    pslConjugateOrInverse (P.generator j) b ∧ physicalLength (ρ.val.hom (b * a)) ≠ 0 ∧
      s = physicalLength (ρ.val.hom (b * a)) ^ 2 / 2}

theorem pairValues_nonneg (i j : Fin n) (ρ : BorderedWP.MarkedRepresentation P L)
    (s : ℝ) (hs : s ∈ pairValues i j ρ) : 0 ≤ s := by
  rcases hs with h | ⟨_, _, _, _, _, h⟩ <;> rw [h] <;> positivity

private theorem preserves {e : MulAut (Deck G.val)} (he : PreservesPeripheralLabels P e)
    (i : Fin n) (a : Deck G.val) :
    pslConjugateOrInverse (P.generator i) (e a) ↔
      pslConjugateOrInverse (P.generator i) a := by
  have h : pslConjugateOrInverse (P.generator i) (e (P.generator i)) := by
    obtain ⟨b, hb⟩ := he i
    exact ⟨b, Or.inl hb⟩
  constructor
  · intro ha
    have h' := pslConjugateOrInverse_equivalence.trans
      (pslConjugateOrInverse_equivalence.symm h) ha
    simpa only [MulEquiv.symm_apply_apply] using pslConjugateOrInverse_map e.symm h'
  · exact fun ha => pslConjugateOrInverse_equivalence.trans h
      (pslConjugateOrInverse_map e ha)

theorem pairValues_orbit (i j : Fin n) {ρ σ : BorderedWP.MarkedRepresentation P L}
    (h : BorderedWP.MarkingOrbit ρ σ) : pairValues i j ρ = pairValues i j σ := by
  obtain ⟨e, he, u, hu⟩ := h
  have hlen (b a : Deck G.val) :
      physicalLength (σ.val.hom (b * a)) = physicalLength (ρ.val.hom (e b * e a)) := by
    rw [hu, map_mul e]
    simpa only [inv_inv] using physicalLength_conjugate (ρ.val.hom (e b * e a)) u⁻¹
  unfold pairValues
  congr 1
  ext s
  simp only [mem_ofPred_eq, hlen]
  constructor
  · rintro ⟨a, b, ha, hb, hn, hs⟩
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    exact ⟨a, b, (preserves he.1 i a).mp ha, (preserves he.1 j b).mp hb, hn, hs⟩
  · rintro ⟨a, b, ha, hb, hn, hs⟩
    exact ⟨e a, e b, (preserves he.1 i a).mpr ha, (preserves he.1 j b).mpr hb, hn, hs⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Surgery
