import Papers.WP.Proof.Tight.JointTightMotion
import Papers.WP.Proof.Tight.JointTightGoodAxes

/-! Transport of the static tight multicurve tests by a pure geometric marking.
All representatives straighten simultaneously on the reference surface. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightStatic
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
open WP.V5.Local.BasedCarrier TightWords

lemma projected (b : PSLAxis R.val) (z : ℍ)
    (hz : z ∈ TightWords.trace (R := R) (referenceUnorientedWord b.deck)) :
    projection R.val z ∈ pslAxisTrace R.val b := by
  obtain ⟨d, hd, hx⟩ := hz
  obtain ⟨g, he⟩ := pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact hd.symm)
  have hh : axisSet (d : PSL2) = (fun y : ℍ => (g : PSL2) • y) '' range b.axis := by
    rw [← axisSet_eq_range _ b.axis b.isometry b.period b.period_pos b.translates]
    rcases he with he | he
    · rw [he]
      exact FullWordCut.axisSet_conjugate _ _
    rw [he]
    change axisSet ((g : PSL2) * (b.deck : PSL2)⁻¹ * (g : PSL2)⁻¹) = _
    rw [FullWordCut.axisSet_conjugate, FullWordCut.axisSet_inv]
  rw [hh] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, (projection_smul R.val g y).symm⟩

lemma nonperipheral (b : PSLAxis R.val) (i : Fin (p + n)) :
    ¬ atBoundary P (referenceUnorientedWord b.deck) i := by
  rintro ⟨m, hm, hd⟩
  have hax : IsAxial (b.deck : PSL2) :=
    ⟨b.axis, b.isometry, b.period, b.period_pos, b.translates⟩
  apply parabolic_not_axial _ hax
  apply (P.complete _).mpr
  obtain ⟨g, hg | hg⟩ :=
    pslConjugateOrInverse_equivalence.eqvGen_iff.mp (Quot.eqvGen_exact hd)
  · exact ⟨i, g, m, hm, hg⟩
  exact ⟨i, g, -m, neg_ne_zero.mpr hm, by rw [zpow_neg]; exact hg⟩

lemma apart (b c : PSLAxis R.val) (hd : Disjoint (pslAxisTrace R.val b) (pslAxisTrace R.val c)) :
    Apart P (referenceUnorientedWord b.deck) (referenceUnorientedWord c.deck) := by
  constructor
  · exact Set.disjoint_left.mpr fun z hb hc =>
      Set.disjoint_left.mp hd (projected b z hb) (projected c z hc)
  exact Set.disjoint_left.mpr fun i hb _ => nonperipheral (P := P) b i hb

lemma representatives (w : Fin k → ReferenceUnorientedWord R) (h : TightMarked.Static P w) :
    ∃ u : Fin k → PSLAxis R.val, IsSimpleCut R.val u ∧
      ∀ i, referenceUnorientedWord (u i).deck = w i := by
  have hv (i : Fin k) :
      ∃ x : ActualSimpleOriginalCurve R.val, referenceUnorientedWord x.val.deck = w i := by
    obtain ⟨c, hc⟩ := (h.2.1 i).2.1
    have hi : ¬ ∃ j, boundary P j = c := by
      rintro ⟨j, rfl⟩
      refine Fin.addCases (m := p) (n := n) ?_ ?_ j hc
      · intro b hb
        exact (h.2.1 i).2.2.2 b (congrArg (cap₀) hb.symm)
      · intro b hb
        apply (h.2.1 i).2.2.1
        exact (congrArg (cap₀) hb.symm).trans (free_boundary_null (p := p) (k := n) P b)
    obtain ⟨x, hx⟩ := CuspAxisTest.represent c hi
    exact ⟨x, (congrArg Subtype.val hx).trans hc⟩
  choose x hx using hv
  refine ⟨fun i => (x i).val, ⟨fun i => (x i).property, ?_⟩, hx⟩
  intro i j hij
  apply TightGoodAxes.disjoint_of_apart (R := R)
  rw [hx i, hx j]
  exact (h.2.2 i j hij).1

lemma sent (w : Fin k → ReferenceUnorientedWord R) (h : TightMarked.Static P w) :
    TightMarked.Static P (fun i => (m₀) (w i)) := by
  obtain ⟨u, hu, hw⟩ := representatives w h
  obtain ⟨v, hv, hs⟩ := exists_geometrically_transported_simple_axes R.val R.val u hu
    a.deck a.lift (fun d z => a.lift_equivariant d z) (fun i => CuspTransfer.axial a (u i))
  have he (i) : (m₀) (w i) = referenceUnorientedWord (v i).deck := by
    rw [← hw, CuspTransfer.send_mk, hv]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    apply h.1
    simpa only [TightMotion.back] using
      congrArg (CuspTransfer.send a.deck.symm.toMonoidHom) hij
  · intro i
    have hsi : TightWords.Simple P ((m₀) (w i)) :=
      ⟨CuspAxisTest.cycle P ⟨v i, hs.1 i⟩, (he i).symm⟩
    refine ⟨TightWords.simple_primitive hsi, hsi, ?_, ?_⟩
    · intro h0
      apply (h.2.1 i).2.2.1
      apply (TightMotion.cap a _ _).mp
      rw [CuspTransfer.send_mk, map_one]
      exact h0
    intro b hb
    apply (h.2.1 i).2.2.2 b
    apply (TightMotion.cap a _ _).mp
    rw [CuspTransfer.peripheral]
    exact hb
  intro i j hij
  change Apart P ((m₀) (w i)) ((m₀) (w j))
  rw [he, he]
  exact apart _ _ (hs.2 i j hij)

/-- Relabelling by a pure mapping class preserves the entire static predicate. -/
theorem motion (w : Fin k → ReferenceUnorientedWord R) :
    TightMarked.Static P (fun i => (m₀) (w i)) ↔ TightMarked.Static P w := by
  refine ⟨fun h => ?_, sent a w⟩
  have hu := sent (a.symm P) _ h
  change TightMarked.Static P (fun i =>
    CuspTransfer.send a.deck.symm.toMonoidHom ((m₀) (w i))) at hu
  simpa only [TightMotion.back] using hu

end WP.V5.GenuineChildCut.TightStatic
