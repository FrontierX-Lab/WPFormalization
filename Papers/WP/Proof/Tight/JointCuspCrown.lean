import Papers.WP.Proof.Tight.JointCuspCuff
import Papers.WP.Proof.Local.Complement.AxisContainment

/-! The actual planar chamber of an axis becoming a protected peripheral. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspCrown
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
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner
open CuspLens
open CuspCuff CuspCylinder WP.V5.Local.CoreCover

section

variable {Δ : SurfaceGroup} (b : ActualSimpleOriginalCurve Δ)
  (c : Vertex Δ (CuspGuard.singleton b.val))

lemma boundary (hf : componentAction Δ (CuspGuard.singleton b.val) b.val.deck c = c) :
    range b.val.axis ⊆ frontier (CutTree.componentRegion Δ (CuspGuard.singleton b.val) c) := by
  let A := CuspGuard.singleton b.val
  have hc := WP.V5.Local.Complement.stabilizer_axis_in_closure Δ A (CuspGuard.simple b)
    c b.val.deck ((mem_componentStabilizer_iff _ _ _ _).mpr hf)
    ⟨b.val.axis, b.val.isometry, b.val.period, b.val.period_pos, b.val.translates⟩
  rw [axisSet_eq_range _ _ b.val.isometry _ b.val.period_pos b.val.translates] at hc
  rintro z hz
  refine ⟨hc hz, fun hi => ?_⟩
  have h := (interior_subset hi).1
  exact h (mem_iUnion.mpr ⟨0, mem_image_of_mem _ hz⟩)

end

variable {p k g : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))} (L : Fin p → ℝ)
  (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
  (E : ReferencePants R P g) (m : ℕ) (r : Fin p) (y : ActualSimpleOriginalCurve R.val)

local notation "G" => markedImage ρ
local notation "e₀" => markedReferenceDeckEquiv ρ
local notation "r₀" => Fin.castAdd (k + 1) r

include E in
theorem exists_based (hs : Stable g p) (hm : p ≤ m)
    (hy : word P m y.val.deck = word P m (P.generator (r₀))) : Based y P m := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  have hn : word P m (P.generator (r₀)) ≠ word P m 1 := by
    intro h
    exact protected_nonzero hs P E r (projection_mono P hm
      (a := referenceUnorientedWord (P.generator (r₀))) (b := referenceUnorientedWord 1) h)
  exact from_shore y P m l (r₀) ((CuspCriterion.word_iff l P E m (r₀)
    (CuspGuard.singleton y.val) (CuspGuard.simple y) hn).mp hy)

include E in
theorem actual (hs : Stable g p) (hm : p ≤ m)
    (hy : word P m y.val.deck = word P m (P.generator (r₀))) :
    ∃ (b : ActualSimpleOriginalCurve (G)) (c : Vertex (G) (CuspGuard.singleton b.val))
      (a : ℕ) (S : CofiniteSurfaceGroup) (Q : PeripheralSystem S.val a)
      (_ : ReferencePants S Q 0) (i j : Fin a) (ι : Deck S.val →* Deck R.val),
      b.val.deck = (e₀) y.val.deck ∧
      range b.val.axis ⊆ frontier (CutTree.componentRegion (G) (CuspGuard.singleton b.val) c) ∧
      Nontrivial (DownstairsVertex (G) (CuspGuard.singleton b.val)) ∧
      Annular L ρ Q i j m ι b c := by
  obtain ⟨a, S, Q, D, i, j, ι, v, hij, h, hb, hf⟩ := exists_based E m r y hs hm hy
  obtain ⟨b, he⟩ := CuspWindow.marked L ρ y
  obtain ⟨F, hF, hAct⟩ := ρ.property.marking
  let A := CuspGuard.singleton y.val
  let B := CuspGuard.singleton b.val
  obtain ⟨T, hT, _⟩ := exists_original_transported_chamber_equiv R.val (G)
    A B (CuspGuard.simple y) (CuspGuard.simple b) 0 (e₀) (fun _ => he) R.property.2 F hF hAct
  have hp : word P p y.val.deck = word P p (P.generator (r₀)) :=
    projection_mono P hm (a := referenceUnorientedWord y.val.deck)
      (b := referenceUnorientedWord (P.generator (r₀))) hy
  have hN := CuspSides.marked ρ E y p _ (protected_nonzero hs P E r) hp b he
  have hk (d : Deck R.val) :
      componentAction (G) B ((e₀) d) (T v) = T v ↔ ∃ u, ι u = d := by
    rw [← hT, T.injective.eq_iff, h.2]
  refine ⟨b, T v, a, S, Q, D, i, j, ι, he, boundary b (T v) ?_, hN,
    hij, h.1, hk, ?_, hf⟩
  · rw [he, hk]
    rcases hb with hb|hb
    · exact ⟨_, hb⟩
    exact ⟨(Q.generator i)⁻¹, by rw [map_inv, hb, inv_inv]⟩
  rwa [he, MulEquiv.symm_apply_apply]

end WP.V5.GenuineChildCut.CuspCrown
end
