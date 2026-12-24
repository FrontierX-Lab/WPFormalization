import Papers.WP.Proof.Tight.JointTightGeometry
import Papers.WP.Proof.Local.FullWordCut.AxisSets

/-! Good tight tuples give disjoint simple cuts on the actual reference surface. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightGoodAxes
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

open WP.V5.Local.BasedCarrier

/-- A meeting downstairs lifts to an intersection of the traces of the
unoriented words, since both traces include all conjugate axes. -/
theorem disjoint_of_apart {R : CofiniteSurfaceGroup} (a b : PSLAxis R.val)
    (h : Disjoint (TightWords.trace (R := R) (referenceUnorientedWord a.deck))
      (TightWords.trace (R := R) (referenceUnorientedWord b.deck))) :
    Disjoint (pslAxisTrace R.val a) (pslAxisTrace R.val b) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
  obtain ⟨g, hg⟩ := (projection_eq_iff R.val y x).mp he
  refine Set.disjoint_left.mp h (show x ∈ _ from ?_) ?_
  · exact ⟨a.deck, rfl, by
      rwa [axisSet_eq_range _ a.axis a.isometry a.period a.period_pos a.translates]⟩
  refine ⟨g * b.deck * g⁻¹, ?_, ?_⟩
  · exact (Quot.sound (r := pslConjugateOrInverse (Γ := R.val))
      (a := b.deck) (b := g * b.deck * g⁻¹) ⟨g, Or.inl rfl⟩).symm
  change x ∈ axisSet ((g : PSL2) * (b.deck : PSL2) * (g : PSL2)⁻¹)
  rw [FullWordCut.axisSet_conjugate,
    axisSet_eq_range _ b.axis b.isometry b.period b.period_pos b.translates]
  exact ⟨y, hy, hg⟩

variable {g p n k : ℕ} {L : Fin p → ℝ} {K : Fin n → ℝ}
  {X : TightSurface jointGeometry g p n L K}
local notation "R₀" => actualWPReference g (p+n) (wpSlice_admissible X).1
local notation "P₀" => actualWPPeripheral g (p+n) (wpSlice_admissible X).1
local notation "Q₀" => TightGeometry.geodesics
local notation "C₀" => cappedWord (p := p) (k := n) (P₀)

/-- A proper tight tuple has simple axis representatives with distinct
nontrivial capped words, all different from the protected boundary words. -/
theorem exists_axes (γ : Fin k → (Q₀).Geodesic g p n L K X) (h : (Q₀).GoodTuple γ) :
    ∃ u : Fin k → PSLAxis (R₀).val, IsSimpleCut (R₀).val u ∧
      (∀ i, referenceUnorientedWord (u i).deck = (γ i).val) ∧
      (∀ i, word (P₀) p (u i).deck ≠ word (P₀) p 1) ∧
      Injective (fun i => word (P₀) p (u i).deck) ∧
      ∀ i (b : Fin p), word (P₀) p (u i).deck ≠ word (P₀) p ((P₀).generator (b.castAdd n)) := by
  have representable (i : Fin k) :
      ∃ a : ActualSimpleOriginalCurve (R₀).val, referenceUnorientedWord a.val.deck = (γ i).val := by
    have hs : TightWords.Simple (P₀) (γ i).val := (h.2.1 i).2.2.1
    obtain ⟨c, hc⟩ := hs
    have hi : ¬ ∃ j, boundary (P₀) j = c := by
      rintro ⟨j, rfl⟩
      refine Fin.addCases (m := p) (n := n) ?_ ?_ j hc
      · intro b hb
        apply (h.2.1 i).2.2.2.2 b
        exact congrArg (C₀) hb.symm
      · intro b hb
        apply (h.2.1 i).2.2.2.1
        exact (congrArg (C₀) hb.symm).trans (free_boundary_null (p := p) (k := n) (P₀) b)
    obtain ⟨a, ha⟩ := CuspAxisTest.represent c hi
    exact ⟨a, (congrArg Subtype.val ha).trans hc⟩
  choose a ha using representable
  let u := fun i => (a i).val
  have hcap (i : Fin k) (d : Deck (R₀).val)
      (hd : word (P₀) p (u i).deck = word (P₀) p d) :
      (Q₀).cap (γ i) = (C₀) (referenceUnorientedWord d) :=
    (congrArg (C₀) (ha i).symm).trans
      ((CuspDefect.projection_eq_capped (p := p) (k := n) (P₀)
        (referenceUnorientedWord (u i).deck) (referenceUnorientedWord d)).mp hd)
  refine ⟨u, ⟨fun i => (a i).property, ?_⟩, ha, ?_, ?_, ?_⟩
  · intro i j hij
    apply disjoint_of_apart (R := R₀)
    change Disjoint (TightWords.trace (referenceUnorientedWord (a i).val.deck))
      (TightWords.trace (referenceUnorientedWord (a j).val.deck))
    rw [ha i, ha j]
    exact (h.2.2 i j hij).1
  · exact fun i hi => (h.2.1 i).2.2.2.1 (hcap i 1 hi)
  · intro i j hij
    have he : (Q₀).cap (γ i) = (Q₀).cap (γ j) :=
      (hcap i (u j).deck hij).trans (congrArg (C₀) (ha j))
    apply h.1
    rcases le_total ((Q₀).length (γ i)) ((Q₀).length (γ j)) with hle | hle
    · exact (h.2.1 j).2.1.2 _ he hle
    · exact ((h.2.1 i).2.1.2 _ he.symm hle).symm
  exact fun i b hi => (h.2.1 i).2.2.2.2 b (hcap i _ hi)

end WP.V5.GenuineChildCut.TightGoodAxes
