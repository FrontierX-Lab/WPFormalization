import Papers.WP.Proof.Tight.JointTightFixed
import Papers.WP.Proof.Tight.JointCuspLens

/-! Transport the cancellation and two arc estimates to the original marking. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightWall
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
open WP.Geometry.HyperbolicModel.ConvexDomain

open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open CuspSecant CuspPair
open WP.V5.Local.Statements
open CuspGuard CuspChallenge
open TightFixed TightSlide TightReduce

variable {R : CofiniteSurfaceGroup} {n k g : ℕ} {P : PeripheralSystem R.val n}
    {A : Fin n → ℝ} (p : ℕ) (ρ : MarkedRepresentation P A)
    (E : ReferencePants R P g) (j : Fin k ↪ Fin (pantsDimension g n))
local notation "G" => markedImage ρ
local notation "e" => markedReferenceDeckEquiv ρ
local notation "U" => E.axis ∘ j
local notation "V" => Vertex R.val (U)
local notation "S" => TightFixed.free p ρ

def Fence : Prop :=
  ∀ i : Fin k, ∀ m : ℤ, ¬(3 : ℤ) ∣ m → ∀ x : Deck R.val, CuspStraight.Embedded x →
    (∃ v : V, x • v = v) → word P p x = word P p (((U) i).deck ^ m) →
      (m = 1 ∨ m = -1) ∧
        physicalLength (ρ.val.hom ((U) i).deck) ≤ physicalLength (ρ.val.hom x)

variable (B : Fin k → PSLAxis (BorderedWP.markedImage ρ))
    (hb : ∀ i, (B i).deck = markedReferenceDeckEquiv ρ ((E.axis ∘ j) i).deck)
    (T : Vertex R.val (E.axis ∘ j) ≃ Vertex (BorderedWP.markedImage ρ) B)
    (hT : ∀ d v, T (d • v) = (markedReferenceDeckEquiv ρ d) • T v)

include hb hT in
lemma lower (h : Fence p ρ E j) : Lower ρ B (S) := by
  intro i d q hd b he m hm hc hx
  let z := closing ρ b d m
  let x := (e).symm z
  have hq : (e) x = z := (e).apply_symm_apply _
  have hfix : ∃ v : V, x • v = v := TightFixed.back ρ E j B T hT x (by rw [hq]; exact hc)
  have hw : word P p x = word P p (((U) i).deck ^ m) := by
    have hd' := (word_one P p _).mpr (TightFixed.pull p ρ d hd)
    unfold x z closing
    rw [map_mul, CuspCorner.reduce p _ _ hd', he]
    apply Quot.sound
    apply Or.inl
    refine ⟨((e).symm q)⁻¹, Or.inl ?_⟩
    change _ = _ * (e).symm ((q * (B i).deck * q⁻¹) ^ m) * _
    rw [hb, map_zpow, map_mul, map_mul, map_inv, MulEquiv.symm_apply_apply,
      CuspLabels.conjugate_zpow]
    group
  refine ⟨(h i m hm x hx hfix hw).1, ?_⟩
  have hu := (h i m hm x hx hfix hw).2
  have hleft : b.val.period = physicalLength (ρ.val.hom ((U) i).deck) := by
    rw [he]
    change (B i).period = _
    have hc := psl_period_eq_translationLength _ _ (B i).isometry _
      (B i).period_pos (B i).translates
    rw [hb] at hc
    exact hc
  rw [hleft]
  refine hu.trans_eq ?_
  exact congrArg physicalLength (congrArg Subtype.val hq)

variable (y : ActualSimpleOriginalCurve R.val)
    (a : ActualSimpleOriginalCurve (BorderedWP.markedImage ρ))
    (hy : a.val.deck = markedReferenceDeckEquiv ρ y.val.deck)

include hy in
lemma minimal (h : ∀ x : Deck R.val, word P p x = word P p y.val.deck →
    physicalLength (ρ.val.hom y.val.deck) ≤ physicalLength (ρ.val.hom x)) :
    Shortest ρ a (S) := by
  intro d hd
  have hl := psl_period_eq_translationLength _ _ a.val.isometry _ a.val.period_pos a.val.translates
  rw [hy] at hl ⊢
  have hd' := (word_one P p _).mpr (TightFixed.pull p ρ d hd)
  have hk := h _ (CuspCorner.reduce p y.val.deck ((e).symm d)⁻¹
    ((word_inv P p _).trans hd'))
  refine hl.trans_le (hk.trans_eq ?_)
  rw [map_mul, map_inv]
  have he : ρ.val.hom ((e).symm d) = d := congrArg Subtype.val ((e).apply_symm_apply d)
  rw [he]
  rfl

include hb hT hy in
theorem reject (hB : IsSimpleCut (G) B) (h : Fence p ρ E j)
    (hmin : ∀ x : Deck R.val, word P p x = word P p y.val.deck →
      physicalLength (ρ.val.hom y.val.deck) ≤ physicalLength (ρ.val.hom x))
    (hmod : Modulo (U) (Subgroup.normalClosure (CuspDefect.freeSet P p)) y.val.deck)
    (i : Fin k) (hc : Cross ((U) i) y) : False := by
  have hy' : ¬∃ v : V, y.val.deck • v = v := by
    intro he
    rcases TightFixed.disjoint E j y he i with hd | he'
    · exact hc.2 hd
    exact hc.1 (pslConjugateOrInverse_equivalence.symm he')
  have hn (l : Fin k) : ¬pslConjugateOrInverse (B l).deck a.val.deck := by
    intro he
    rw [hb, hy] at he
    have h' : pslConjugateOrInverse ((U) l).deck y.val.deck := by
      simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
        CuspLens.push (e).symm.toMonoidHom he
    by_cases hl : l = i
    · subst l
      exact hc.1 (pslConjugateOrInverse_equivalence.symm h')
    apply hc.2
    rw [pslAxisTrace_eq_of_conjugateOrInverse _ _ h']
    exact (CuspAdapted.simple E j).2 i l (Ne.symm hl)
  have hh : (TightTurn.hits B a.val).Nonempty := by
    by_contra hn
    have hopen (s : ℝ) : a.val.axis s ∈ CutTree.cutOpen (G) B :=
      not_not.mp fun h => hn ⟨s, h⟩
    obtain ⟨v, hv⟩ := continuous_axis_in_component (G) B a.val.axis
      a.val.isometry.continuous hopen
    have hf := axial_in_component_fixes (G) B a.val.deck a.val.axis
      a.val.period a.val.translates v hv
    rw [hy] at hf
    exact hy' (TightFixed.back ρ E j B T hT _ ⟨v, hf⟩)
  obtain ⟨v, hv⟩ := TightFixed.mod_fixed p ρ E j B T hT _ hmod
  have ht := TightTurn.backtrack B hB a.val hn (S) (TightFixed.fixed p ρ E j B T hT)
    hh v (by rw [hy]; exact hv)
  exact impossible ρ B a (S) hB (minimal p ρ y a hy hmin) (lower p ρ E j B hb T hT h) ht

theorem exclude (h : Fence p ρ E j)
    (hmin : ∀ x : Deck R.val, word P p x = word P p y.val.deck →
      physicalLength (ρ.val.hom y.val.deck) ≤ physicalLength (ρ.val.hom x))
    (hmod : Modulo (U) (Subgroup.normalClosure (CuspDefect.freeSet P p)) y.val.deck)
    (i : Fin k) (hc : Cross ((U) i) y) : False := by
  obtain ⟨F, hF, hAct⟩ := ρ.property.marking
  have hs := CuspAdapted.simple E j
  obtain ⟨W, hw, hW⟩ := exists_geometrically_transported_simple_axes
    R.val (G) (U) hs (e) F hAct (fun l => CuspDescent.axial ρ ((U) l))
  obtain ⟨Y, hY, hY'⟩ := exists_geometrically_transported_simple_axes
    R.val (G) (CuspGuard.singleton y.val) (CuspGuard.simple y) (e) F hAct
    (fun _ => CuspDescent.axial ρ y.val)
  obtain ⟨Z, hz, _⟩ := exists_original_transported_chamber_equiv R.val (G)
    (U) W hs hW i (e) hw R.property.2 F hF hAct
  exact reject p ρ E j W hw Z hz y ⟨Y 0, hY'.1 0⟩ (hY 0) hW h hmin hmod i hc

end WP.V5.GenuineChildCut.TightWall
end
