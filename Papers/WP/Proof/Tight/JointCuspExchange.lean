import Papers.WP.Proof.Tight.JointCuspChallenge
import Papers.WP.Proof.Tight.JointCuspCorner

/-! Two lifted pairs of complementary arcs suffice for the strict exchange
of capped classes, with no need for the cycles to be interior. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspExchange
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier

variable {p k : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))}
  (L : Fin p → ℝ)
  (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
  (a : PSLAxis R.val) (t : ℝ) (m : ℕ) (y : ActualSimpleOriginalCurve R.val)

def Lifting : Prop :=
  ∃ (w : PSLAxis (markedImage ρ)) (A B K : Deck R.val) (v u : ℍ),
    pslConjugateOrInverse a.deck A ∧ pslConjugateOrInverse y.val.deck B ∧
    word P m K = word P m 1 ∧ v ∈ range w.axis ∧ u ∉ range w.axis ∧
    ρ.val.hom A • ρ.val.hom K • u ∈ range w.axis ∧ v ≠ ρ.val.hom A • ρ.val.hom K • u ∧
    dist v (ρ.val.hom K • u) + dist v (ρ.val.hom A • ρ.val.hom K • u) = t ∧
    dist v u + dist v (ρ.val.hom B • u) = len ρ y ∧
    ∃ c z : Cycle P, Away a c ∧ c.val = referenceUnorientedWord (A * K) ∧
      z.val = referenceUnorientedWord (B * K⁻¹)

theorem exchange (hm : p ≤ m) (h : Lifting L ρ a t m y) : Exchange L ρ a t m y := by
  obtain ⟨w, A, B, K, v, u, hA, hB, hK, hv, hu, hw, hn, ht, hy, c, z, hc, hc', hz⟩ := h
  refine ⟨c, z, hc, ?_, ?_, ?_⟩
  · have hp : word P p K = word P p 1 := projection_mono P hm
      (a := referenceUnorientedWord K) (b := referenceUnorientedWord 1) hK
    rw [hc']
    change word P p (A * K) = _
    rw [CuspCorner.reduce p A K hp]
    exact Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hA))
  · rw [hz]
    change word P m (B * K⁻¹) = _
    rw [CuspCorner.reduce m B K⁻¹ ((word_inv P m K).trans hK)]
    exact Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hB))
  have hs := CuspCorner.shorter ρ w A B K v u hv hu hw hn c z hc' hz
  rwa [ht, hy] at hs

end WP.V5.GenuineChildCut.CuspExchange
end
