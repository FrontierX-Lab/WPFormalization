import Papers.WP.Proof.Tight.JointCuspLens
import Papers.WP.Proof.Local.CutTree.EllipticAxes

/-! The remaining geometric requirement uses only the planar side of a
single capped peripheral, independent of the competing axis. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspWindow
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

variable {p k g : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))} (L : Fin p → ℝ)
  (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
  (E : ReferencePants R P g) (j : Fin (pantsDimension g (p + (k + 1))))
  (m : ℕ) (y : ActualSimpleOriginalCurve R.val)

local notation "G" => markedImage ρ
local notation "e₀" => markedReferenceDeckEquiv ρ
local notation "a₀" => E.axis j

theorem marked (x : ActualSimpleOriginalCurve R.val) :
    ∃ a : ActualSimpleOriginalCurve (G), a.val.deck = (e₀) x.val.deck := by
  obtain ⟨F, _, hF⟩ := ρ.property.marking
  obtain ⟨b, hb, h⟩ := exists_geometrically_transported_simple_axes
    R.val (G) (CuspGuard.singleton x.val) (CuspGuard.simple x) (e₀) F hF
    (fun _ => CuspDescent.axial ρ x.val)
  exact ⟨⟨b 0, h.1 0⟩, hb 0⟩

theorem meets (h : Cross (a₀) y)
    (a b : ActualSimpleOriginalCurve (G)) (ha : a.val.deck = (e₀) (a₀).deck)
    (hb : b.val.deck = (e₀) y.val.deck) :
    ¬ pslConjugateOrInverse b.val.deck a.val.deck ∧ (CuspHits.times b a).Nonempty := by
  constructor
  · rw [ha, hb]
    intro he
    apply h.1
    simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
      CuspLens.push (e₀).symm.toMonoidHom he
  let A := CuspGuard.singleton a.val
  by_contra he
  have hOpen (s : ℝ) : b.val.axis s ∈ CutTree.cutOpen (G) A := by
    intro hv
    obtain ⟨_, hu⟩ := mem_iUnion.mp hv
    exact he ⟨s, hu⟩
  obtain ⟨v, hv⟩ := continuous_axis_in_component (G) A
    b.val.axis b.val.isometry.continuous hOpen
  have hf := axial_in_component_fixes (G) A b.val.deck b.val.axis
    b.val.period b.val.translates v hv
  rw [hb] at hf
  exact CuspGuard.no_fixed ρ E j a ha y h v hf

def Developed : Prop :=
  ∃ (b : ActualSimpleOriginalCurve (G))
    (c : Vertex (G) (CuspGuard.singleton b.val)) (H : C(ℍ, ℂ)),
    b.val.deck = (e₀) y.val.deck ∧
    range b.val.axis ⊆ frontier (CutTree.componentRegion (G) (CuspGuard.singleton b.val) c) ∧
    Coordinates b c H ∧ Vanishing L ρ m b c H

theorem bigon (hs : Stable g p) (r : Fin p) (hm : p ≤ m)
    (hy : word P m y.val.deck = word P m (P.generator (Fin.castAdd (k + 1) r)))
    (h : Cross (a₀) y) (hD : Developed L ρ m y) : CuspBigon.Bigon L ρ E j m y := by
  obtain ⟨a, ha⟩ := marked L ρ ⟨(a₀), E.simple j⟩
  obtain ⟨b, c, H, hb, hc, hH, hV⟩ := hD
  obtain ⟨hne, ht⟩ := meets L ρ E j y h a b ha hb
  have hp : word P p y.val.deck = word P p (P.generator (Fin.castAdd (k + 1) r)) :=
    projection_mono P hm (a := referenceUnorientedWord y.val.deck)
      (b := referenceUnorientedWord (P.generator (Fin.castAdd (k + 1) r))) hy
  have hN := CuspSides.marked ρ E y p _ (protected_nonzero hs P E r) hp b hb
  exact CuspLens.bigon L ρ E j m y a b ha hb c H hH hV hN hc hne ht

def Missing (g p k : ℕ) : Prop :=
  ∃ (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val (p + (k + 1)))
    (_ : ReferencePants R P g) (L : Fin p → ℝ)
    (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
    (m : ℕ) (r : Fin p) (y : ActualSimpleOriginalCurve R.val),
    Stable g p ∧ p ≤ m ∧
    word P m y.val.deck = word P m (P.generator (Fin.castAdd (k + 1) r)) ∧
    ¬ Developed L ρ m y

theorem obstruction (h : CuspObstruction.Blocked g p k) : Missing g p k := by
  obtain ⟨R, P, E, L, i, J, j, ρ, t, m, r, y, hs, _, _, hw, _, ht, he, hl, hy, hc, hf, _⟩ := h
  have hm : p ≤ m := by rcases hc.1 with h|h <;> omega
  refine ⟨R, P, E, L, ρ, m, r, y, hs, hm, hc.2.1, fun hD => ?_⟩
  exact CuspBigon.impossible L i ρ E (j 0) t m r y hs hw ht he hl hc hf
    (bigon L ρ E (j 0) m y hs r hm hc.2.1 hy hD)

end WP.V5.GenuineChildCut.CuspWindow
end
