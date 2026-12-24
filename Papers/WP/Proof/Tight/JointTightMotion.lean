import Papers.WP.Proof.Tight.JointTightMarked

/-! Strict minima of physical length on a capped class are transported by
the pure mapping class group on any mixed face. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightMotion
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
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest

open WP.Critical WP.Critical.CutGraphData TightChildPieces
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison

variable {R : CofiniteSurfaceGroup} {p n k : ℕ} {P : PeripheralSystem R.val (p + n)}
    (a : PeripheralRelabelling P 1)
local notation "cap₀" => cappedWord (p := p) (k := n) P
local notation "m₀" => CuspTransfer.send a.deck.toMonoidHom

lemma back (w : ReferenceUnorientedWord R) :
    CuspTransfer.send a.deck.symm.toMonoidHom ((m₀) w) = w := by
  obtain ⟨u, hu⟩ := Quot.exists_rep w
  rw [← show referenceUnorientedWord u = w from hu, CuspTransfer.send_mk, CuspTransfer.send_mk]
  exact congrArg referenceUnorientedWord (a.deck.symm_apply_apply u)

lemma caps (w v : ReferenceUnorientedWord R) (h : (cap₀) w = (cap₀) v) :
    (cap₀) ((m₀) w) = (cap₀) ((m₀) v) := by
  apply (CuspDefect.projection_eq_capped P _ _).mp
  obtain ⟨d, hd⟩ := Quot.exists_rep w
  obtain ⟨e, he⟩ := Quot.exists_rep v
  rw [← hd, ← he] at h ⊢
  exact TightDescriptor.caps a d e ((CuspDefect.projection_eq_capped P _ _).mpr h)

theorem cap (w v : ReferenceUnorientedWord R) :
    (cap₀) ((m₀) w) = (cap₀) ((m₀) v) ↔ (cap₀) w = (cap₀) v := by
  refine ⟨fun h => ?_, caps a w v⟩
  have ht := caps (a.symm P) _ _ h
  change (cap₀) (CuspTransfer.send a.deck.symm.toMonoidHom ((m₀) w)) =
    (cap₀) (CuspTransfer.send a.deck.symm.toMonoidHom ((m₀) v)) at ht
  rwa [back, back] at ht

variable {A : Fin (p + n) → ℝ} (ρ : MarkedRepresentation P A)

theorem length (w : ReferenceUnorientedWord R) :
    TightWords.length (toMarkedClass (a.move P A ρ)) w =
      TightWords.length (toMarkedClass ρ) ((m₀) w) := by
  obtain ⟨u, hu⟩ := Quot.exists_rep w
  rw [← show referenceUnorientedWord u = w from hu, CuspTransfer.send_mk,
    TightWords.physical, TightWords.physical]
  rfl

theorem wins (w : ReferenceUnorientedWord R) :
    TightMarked.Wins (toMarkedClass (a.move P A ρ)) w ↔
      TightMarked.Wins (toMarkedClass ρ) ((m₀) w) := by
  unfold TightMarked.Wins
  simp_rw [length]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro v
    let u := CuspTransfer.send a.deck.symm.toMonoidHom v
    have hb : (m₀) u = v := back (a.symm P) v
    rw [← hb]
    exact fun hc hv hl => congrArg (m₀) (h u ((cap a u w).mp hc) hv hl)
  rintro ⟨hp, h⟩
  refine ⟨hp, ?_⟩
  intro v hc hv hl
  have hu := congrArg (CuspTransfer.send a.deck.symm.toMonoidHom)
    (h _ (caps a v w hc) hv hl)
  rwa [back, back] at hu

end WP.V5.GenuineChildCut.TightMotion
end
