import Papers.WP.Proof.Tight.JointCuspChallenge
import Papers.WP.Proof.Tight.JointCuspStays
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutMarkedEquivarianceBetween
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeReferenceCuffSides
import Papers.WP.Proof.Tight.JointCuspPair
import Papers.WP.Proof.Tight.JointCuspObstruction
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedChamberComparison
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeComponentsBetween
import Papers.WP.Proof.Local.BorderedSource.SingletonWaistComponents
import Papers.WP.Proof.Tight.JointCuspSecant
import Papers.WP.Proof.Geometry.ConvexGeodesicBoundaryCrossing

/-! Every transverse word acts without a fixed chamber in every marking. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspGuard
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
open WP.V5.Local.CoreSL WP.V5.Local.Statements

abbrev singleton {Γ : SurfaceGroup} (a : PSLAxis Γ) : Fin 1 → PSLAxis Γ := fun _ => a

lemma physical {Γ : SurfaceGroup} (a : PSLAxis Γ) (v : Vertex Γ (singleton a)) :
    ∃ c : FN.CutComponent a,
      CutTree.componentRegion Γ (singleton a) v = FN.componentRegion a c := by
  obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe v
  have hOpen : z.val ∈ cutComplement a := (singleton_physical_cutOpen Γ a).subset z.property
  let t : FN.CutPoint a := ⟨z.val, hOpen⟩
  refine ⟨ConnectedComponents.mk t, ?_⟩
  rw [componentRegion_eq_componentIn Γ (singleton a) v z hz]
  change connectedComponentIn (CutTree.cutOpen Γ (fun _ : Fin 1 => a)) z.val = _
  refine (congrArg (fun S => connectedComponentIn S z.val)
    (singleton_physical_cutOpen Γ a)).trans ?_
  rw [connectedComponentIn_eq_image hOpen]
  ext y
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, ConnectedComponents.coe_eq_coe'.mpr hw, rfl⟩
  rintro ⟨w, hw, rfl⟩
  exact ⟨w, ConnectedComponents.coe_eq_coe'.mp hw, rfl⟩

lemma simple {Γ : SurfaceGroup} (a : ActualSimpleOriginalCurve Γ) :
    IsSimpleCut Γ (singleton a.val) :=
  ⟨fun _ => a.property, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩

variable {p k g : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))}
  {L : Fin p → ℝ}
  (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
  (E : ReferencePants R P g) (j : Fin (pantsDimension g (p + (k + 1))))

local notation "G" => markedImage ρ
local notation "e₀" => markedReferenceDeckEquiv ρ

theorem no_fixed (b : ActualSimpleOriginalCurve (G))
    (hb : b.val.deck = (e₀) (E.axis j).deck)
    (y : ActualSimpleOriginalCurve R.val) (hy : Cross (E.axis j) y)
    (v : Vertex (G) (singleton b.val)) :
    componentAction (G) (singleton b.val) ((e₀) y.val.deck) v ≠ v := by
  intro h
  obtain ⟨F,hF,hAct⟩ := ρ.property.marking
  let a : ActualSimpleOriginalCurve R.val := ⟨E.axis j, E.simple j⟩
  let A := singleton a.val
  obtain ⟨T,hT,_⟩ := exists_original_transported_chamber_equiv R.val (G)
    A (singleton b.val) (simple a) (simple b) 0 (e₀) (fun _ => hb) R.property.2 F hF hAct
  obtain ⟨w, rfl⟩ := T.surjective v
  have hFix : componentAction R.val A y.val.deck w = w :=
    T.injective ((hT _ _).trans h)
  obtain ⟨c, hc⟩ := physical a.val w
  have hStab : y.val.deck ∈ FN.componentStabilizer a.val c := by
    change (fun z : ℍ => (y.val.deck : PSL2) • z) '' FN.componentRegion a.val c =
      FN.componentRegion a.val c
    rw [← hc, ← componentRegion_move]
    exact congrArg (CutTree.componentRegion R.val A) hFix
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  rcases CuspStays.inside l E j c y.val hStab with hd | he
  · exact hy.2 hd
  exact hy.1 (pslConjugateOrInverse_equivalence.symm he)

end WP.V5.GenuineChildCut.CuspGuard
end

/-! A shortest counterexample forbids even the local two-gap configuration
before straightening. It is enough that the first corner fix a marked chamber. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspGap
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
open WP.V5.Local.Statements CuspPartition CuspInner CuspPair CuspStraight

variable {p k g : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))}
  (L : Fin p → ℝ) (i : Fin p)
  (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
  (E : ReferencePants R P g) (j : Fin (pantsDimension g (p + (k + 1))))
  (t : ℝ) (m : ℕ) (r : Fin p) (y : ActualSimpleOriginalCurve R.val)

local notation "G" => markedImage ρ
local notation "e₀" => markedReferenceDeckEquiv ρ
local notation "a₀" => E.axis j
local notation "f₀" => ρ.val.hom
local notation "p₀" u:max => P.generator (Fin.castAdd (k + 1) u)

def Fixed (d : Deck R.val) : Prop :=
  ∃ b : ActualSimpleOriginalCurve (G), b.val.deck = (e₀) (a₀).deck ∧
    ∃ v : Vertex (G) (CuspGuard.singleton b.val),
      componentAction (G) (CuspGuard.singleton b.val) ((e₀) d) v = v

lemma first_bound (hs : Stable g p) (ht : t ≤ L i) (hl : LocalMinimum L i ρ (a₀) t)
    (d : Deck R.val) (hd : Embedded d) (hm : word P p d = word P p (p₀ i))
    (hf : Fixed L ρ E j d) : t ≤ physicalLength ((f₀) d) := by
  have hn : d ≠ 1 := fun h => protected_nonzero hs P E i (hm.symm.trans (by rw [h]))
  rcases realize P d hn hd with ⟨w, he⟩ | ⟨x, rfl⟩
  · rw [← CuspCorner.cycle ρ _ _ he]
    exact ht.trans_eq (boundary_value L g ρ hs E i _ ⟨w, rfl⟩ (by rw [he]; exact hm)).symm
  by_contra! h
  have hx := hl x (Or.inl ⟨i, hm, h.le.trans ht, Or.inr h⟩)
  obtain ⟨b, hb, c, hc⟩ := hf
  exact CuspGuard.no_fixed ρ E j b hb x hx c hc

include E in
lemma second_bound (hs : Stable g p) (hc : Counter L i ρ t m r y) (hf : First L i ρ t y)
    (d : Deck R.val) (hd : Embedded d) (hm : word P m d = word P m y.val.deck) :
    len ρ y ≤ physicalLength ((f₀) d) := by
  have hr : p ≤ m := by rcases hc.1 with h|h <;> omega
  have he : word P p d = word P p (p₀ r) :=
    projection_mono P hr (a := referenceUnorientedWord d)
      (b := referenceUnorientedWord (p₀ r)) (hm.trans hc.2.1)
  have hn : d ≠ 1 := fun h => protected_nonzero hs P E r (he.symm.trans (by rw [h]))
  rcases realize P d hn hd with ⟨w, hw⟩ | ⟨x, rfl⟩
  · rw [← CuspCorner.cycle ρ _ _ hw]
    exact hc.2.2.trans_eq (boundary_value L g ρ hs E r _ ⟨w, rfl⟩ (by rw [hw]; exact he)).symm
  by_contra! h
  exact (not_lt.mpr (hf x (CuspChallenge.shorter L i ρ t m r y hc x hm h))) h

def Configuration : Prop :=
  ∃ (w : PSLAxis (G)) (A B K : Deck R.val) (v u : ℍ),
    pslConjugateOrInverse (a₀).deck A ∧ pslConjugateOrInverse y.val.deck B ∧
    word P m K = word P m 1 ∧ v ∈ range w.axis ∧ u ∉ range w.axis ∧
    (f₀) A • (f₀) K • u ∈ range w.axis ∧ v ≠ (f₀) A • (f₀) K • u ∧
    dist v ((f₀) K • u) + dist v ((f₀) A • (f₀) K • u) = t ∧
    dist v u + dist v ((f₀) B • u) = len ρ y ∧
    Join ρ u v ((f₀) A • (f₀) K • u) ∧ Join ρ ((f₀) K • u) v ((f₀) B • u) ∧
    Fixed L ρ E j (A * K)

set_option maxHeartbeats 900000 in
-- Combine the two inequalities at the same marked quotient.
theorem impossible (hs : Stable g p) (hw : Wall i P (a₀)) (ht : t ≤ L i)
    (hl : LocalMinimum L i ρ (a₀) t)
    (hc : Counter L i ρ t m r y) (hf : First L i ρ t y) :
    ¬ Configuration L ρ E j t m y := by
  rintro ⟨w, A, B, K, v, u, hA, hB, hK, hv, hu, hw', hn, h₀, h₁, hJ, hJ', hfix⟩
  have hr : p ≤ m := by rcases hc.1 with h|h <;> omega
  have hp : word P p K = word P p 1 :=
    projection_mono P hr (a := referenceUnorientedWord K) (b := referenceUnorientedWord 1) hK
  have hx : word P p (A * K) = word P p (p₀ i) :=
    (CuspCorner.reduce p A K hp).trans ((show word P p A = word P p (a₀).deck from
      Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hA))).trans hw.1)
  have hz : word P m (B * K⁻¹) = word P m y.val.deck :=
    (CuspCorner.reduce m B K⁻¹ ((word_inv P m K).trans hK)).trans
      (Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm hB)))
  have hfirst := first_bound L i ρ E j t hs ht hl (A * K)
    (CuspPair.read ρ _ _ _ _ (by rw [map_mul, mul_smul]) hJ) hx hfix
  have hsecond := second_bound L i ρ E t m r y hs hc hf (B * K⁻¹)
    (CuspPair.read ρ _ _ _ _ (by rw [map_mul, map_inv, mul_smul, inv_smul_smul]) hJ') hz
  have h := CuspCorner.exchange w ((f₀) A) ((f₀) B) ((f₀) K) v u hv hu hw' hn
  rw [h₀, h₁, ← map_mul, ← map_inv, ← map_mul] at h
  exact (not_lt.mpr (add_le_add hfirst hsecond)) h

end WP.V5.GenuineChildCut.CuspGap
end

/-! A genuinely nontrivial protected peripheral after filling singles out
two different complementary regions, also at a positive boundary marking. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspSides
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
open WP.V5.Local.CoreSL WP.V5.Local.Statements

variable {n g : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n}
  {L : Fin n → ℝ} (ρ : MarkedRepresentation P L)
  (E : ReferencePants R P g) (a : ActualSimpleOriginalCurve R.val)

local notation "G" => markedImage ρ
local notation "A" => CuspGuard.singleton a.val

set_option maxHeartbeats 1200000 in
-- Use the original native vertex equivalence to keep the two sides distinct.
include E in
theorem reference (m : ℕ) (i : Fin n)
    (hn : word P m (P.generator i) ≠ word P m 1)
    (he : word P m a.val.deck = word P m (P.generator i)) :
    Nontrivial (DownstairsVertex R.val (A)) := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  have ha := CuspGuard.simple a
  let K := prescribedNativeTuple R.val l (A)
  have hK := prescribedNativeTuple_simple_disjoint R.val l (A) ha
  let D := CuspAdapted.diagram l P (A) ha
  obtain ⟨s, hs, _⟩ := (CuspCriterion.word_iff l P E m i (A) ha hn).mp he
  let e := FiniteCut.MarkedCut.componentEquiv l.group K hK.1 hK.2.1 hK.2.2
    (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l P)
  let f := e.symm.trans (originalNativeCutDownstairsVertexEquiv R.val l (A))
  exact ⟨⟨f (D.edgeVertex (0, s)), f (D.edgeVertex (0, s.rev)), f.injective.ne hs⟩⟩

include E in
theorem marked (m : ℕ) (i : Fin n)
    (hn : word P m (P.generator i) ≠ word P m 1)
    (he : word P m a.val.deck = word P m (P.generator i))
    (b : ActualSimpleOriginalCurve (G)) (hb : b.val.deck = markedReferenceDeckEquiv ρ a.val.deck) :
    Nontrivial (DownstairsVertex (G) (CuspGuard.singleton b.val)) := by
  let B := CuspGuard.singleton b.val
  let e := markedReferenceDeckEquiv ρ
  obtain ⟨F, hF, hAct⟩ := ρ.property.marking
  have ha := CuspGuard.simple a
  have hb' := CuspGuard.simple b
  obtain ⟨T, hT, _⟩ := exists_original_transported_chamber_equiv R.val (G)
    (A) B ha hb' 0 e (fun _ => hb) R.property.2 F hF hAct
  let f := originalTransportedDownstairsEquiv R.val (G) (A) B ha hb' e T hT
  obtain ⟨c, d, hcd⟩ := (reference E a m i hn he).exists_pair_ne
  exact ⟨⟨f c, f d, f.injective.ne hcd⟩⟩

end WP.V5.GenuineChildCut.CuspSides
end

/-! A lifted arc returning to a separating cuff closes in the same
actual chamber stabilizer after either choice of cuff subarc. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspReturning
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
open WP.V5.Local.CoreSL WP.V5.Local.Statements

variable {Γ : SurfaceGroup} (a : ActualSimpleOriginalCurve Γ)
local notation "A" => CuspGuard.singleton a.val
local notation "reg" => CutTree.componentRegion Γ (A)
local notation "down" => CutTree.downstairsComponent Γ (A)

lemma sides :
    ∃ c d : Vertex Γ (A),
      (∀ z, z = (down) c ∨ z = (down) d) ∧
      ∀ v : Vertex Γ (A), ∀ x ∈ range a.val.axis,
        x ∈ closure ((reg) v) → v = c ∨ v = d := by
  let L : LiftedWall Γ (A) := ⟨range a.val.axis, 0, 1, by
    simp only [CuspGuard.singleton, Subgroup.coe_one, one_smul, image_id']⟩
  obtain ⟨c, d, _, _, _, _, _, hg⟩ := wall_two_chambers Γ (A) (CuspGuard.simple a) L
  have h : ∀ v : Vertex Γ (A), ∀ x ∈ range a.val.axis,
      x ∈ closure ((reg) v) → v = c ∨ v = d := by
    intro v x hx hx'
    obtain ⟨U, hU, hxU, hS⟩ := hg x hx
    obtain ⟨z, hz, hzv⟩ := mem_closure_iff_nhds.mp hx' U (hU.mem_nhds hxU)
    rcases hS hz with (hz' | hz') | hz'
    · exact (hzv.1 (by
        change projection Γ z ∈ downstairsCut Γ (A)
        exact mem_iUnion.mpr ⟨0, z, hz', rfl⟩)).elim
    · exact Or.inl (hzv.2.symm.trans hz'.2)
    exact Or.inr (hzv.2.symm.trans hz'.2)
  refine ⟨c, d, ?_, h⟩
  obtain ⟨b, e, _, hb, he, hAll⟩ := singleton_waist_downstairs_at_base_wall Γ a.val a.property
  have h' (v : Vertex Γ (A)) (hv : range a.val.axis ⊆ frontier ((reg) v)) :
      (down) v = (down) c ∨ (down) v = (down) d :=
    (h v _ (mem_range_self 0) (frontier_subset_closure (hv (mem_range_self 0)))).imp
      (congrArg (down)) (congrArg (down))
  intro z
  rcases hAll z with rfl | rfl
  · exact h' b hb
  exact h' e he

lemma returning (hN : Nontrivial (DownstairsVertex Γ (A)))
    (v : Vertex Γ (A)) (g : Deck Γ) (x y : ℍ)
    (hx : x ∈ range a.val.axis) (hy : (g : PSL2) • y ∈ range a.val.axis)
    (hX : x ∈ closure ((reg) v)) (hY : y ∈ closure ((reg) v)) :
    componentAction Γ (A) g v = v := by
  obtain ⟨c, d, hAll, h⟩ := sides a
  have hd : (down) c ≠ (down) d := by
    intro he
    obtain ⟨u, w, huw⟩ := hN.exists_pair_ne
    have hh (z : DownstairsVertex Γ (A)) : z = (down) d :=
      (hAll z).elim (fun e => e.trans he) id
    exact huw ((hh u).trans (hh w).symm)
  let u := componentAction Γ (A) g v
  have hU : (g : PSL2) • y ∈ closure ((reg) u) := by
    let T : ℍ ≃ₜ ℍ := Homeomorph.smul (g : PSL2)
    dsimp only [u]
    rw [componentRegion_move]
    change T y ∈ closure (T '' ((reg) v))
    rw [← T.image_closure]
    exact mem_image_of_mem _ hY
  have he : (down) v = (down) u :=
    (CutTree.Classical.downstairs_component_orbit Γ (A) (CuspGuard.simple a) v u).mpr ⟨g, rfl⟩
  change u = v
  rcases h v x hx hX with hv | hv <;> rcases h u _ hy hU with hu | hu <;>
    rw [hv, hu] at he ⊢
  · exact (hd he).elim
  exact (hd he.symm).elim

lemma chamber (f : ℝ → ℍ) (hf : Continuous f) (s t : ℝ) (hst : s < t)
    (h : ∀ r ∈ Ioo s t, projection Γ (f r) ∉ pslAxisTrace Γ a.val) :
    ∃ v : Vertex Γ (A), f s ∈ closure ((reg) v) ∧ f t ∈ closure ((reg) v) := by
  have hOpen : f '' Ioo s t ⊆ CutTree.cutOpen Γ (A) := by
    rintro _ ⟨r, hr, rfl⟩
    intro hbad
    obtain ⟨_, he⟩ := mem_iUnion.mp hbad
    exact h r hr he
  obtain ⟨x, hx⟩ := exists_between hst
  have hx' : f x ∈ f '' Ioo s t := mem_image_of_mem _ hx
  let z : CutTree.CutPoint Γ (A) := ⟨f x, hOpen hx'⟩
  let v := ConnectedComponents.mk z
  have hSub : f '' Ioo s t ⊆ (reg) v := by
    rw [componentRegion_eq_componentIn Γ (A) v z rfl]
    exact (isPreconnected_Ioo.image f hf.continuousOn).subset_connectedComponentIn hx' hOpen
  have hC : f '' Icc s t ⊆ closure ((reg) v) := by
    rw [← closure_Ioo hst.ne]
    exact (image_closure_subset_closure_image hf).trans (closure_mono hSub)
  exact ⟨v, hC (mem_image_of_mem _ (left_mem_Icc.mpr hst.le)),
    hC (mem_image_of_mem _ (right_mem_Icc.mpr hst.le))⟩

end WP.V5.GenuineChildCut.CuspReturning
end

/-! An outermost geometric bigon on the marked surface, null after
capping the free cusps, rules out the shortest counterexample. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspBigon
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
open WP.V5.Local.Statements CuspPartition CuspInner CuspPair CuspStraight

variable {p k g : ℕ} {R : CofiniteSurfaceGroup}
  {P : PeripheralSystem R.val (p + (k + 1))}
  (L : Fin p → ℝ) (i : Fin p)
  (ρ : MarkedRepresentation P (Fin.append L (fun _ : Fin (k + 1) => 0)))
  (E : ReferencePants R P g) (j : Fin (pantsDimension g (p + (k + 1))))
  (t : ℝ) (m : ℕ) (r : Fin p) (y : ActualSimpleOriginalCurve R.val)

local notation "G" => markedImage ρ
local notation "e₀" => markedReferenceDeckEquiv ρ
local notation "a₀" => E.axis j
local notation "f₀" => ρ.val.hom
local notation "p₀" u:max => P.generator (Fin.castAdd (k + 1) u)
open WP.Geometry.HyperbolicModel.ConvexDomain CuspSecant

lemma off {Γ : SurfaceGroup} (a b : ActualSimpleOriginalCurve Γ) (s t : ℝ)
    (h : Clear b a s t) (ht : b.val.axis t ∈ range a.val.axis) :
    b.val.axis s ∉ range a.val.axis := by
  intro hs
  have he := line_range_eq_of_two_points b.val.axis a.val.axis
    b.val.isometry a.val.isometry (b.val.isometry.injective.ne h.1.ne)
    (mem_range_self s) (mem_range_self t) hs ht
  obtain ⟨r, hr⟩ := exists_between h.1
  exact h.2.2 r hr ⟨_, he.subset (mem_range_self r), rfl⟩

lemma measured (d : Deck R.val) (u : PSLAxis (G)) (hu : u.deck = (e₀) d) :
    u.period = physicalLength ((f₀) d) := by
  have h : u.period = physicalLength (u.deck : PSL2) :=
    psl_period_eq_translationLength _ _ u.isometry _ u.period_pos u.translates
  rw [hu] at h
  exact h

def Bigon : Prop :=
  ∃ (a b : ActualSimpleOriginalCurve (G)) (B K : Deck R.val) (s t u v : ℝ),
    a.val.deck = (e₀) (a₀).deck ∧ b.val.deck = (e₀) B ∧
    pslConjugateOrInverse y.val.deck B ∧ word P m K = word P m 1 ∧
    a.val.axis t = b.val.axis v ∧ a.val.axis s = (f₀) K • b.val.axis u ∧
    Clear a b s t ∧ Clear b a u v

set_option maxHeartbeats 1000000 in
-- Track the actual chamber fixed by the first replacement loop.
theorem configuration (hs : Stable g p) (hw : Wall i P (a₀))
    (ht : t = physicalLength ((f₀) (a₀).deck)) (h : Bigon L ρ E j m y) :
    CuspGap.Configuration L ρ E j t m y := by
  obtain ⟨a, b, B, K, s, l, u, v, ha, hb, hB, hK, he, hq, h₀, h₁⟩ := h
  have hA : (a.val.deck : PSL2) = (f₀) (a₀).deck := congrArg Subtype.val ha
  have hB' : (b.val.deck : PSL2) = (f₀) B := congrArg Subtype.val hb
  have hz : (f₀) (a₀).deck • (f₀) K • b.val.axis u = a.val.axis (s + a.val.period) := by
    rw [← hq, ← hA, a.val.translates]
  refine ⟨a.val, (a₀).deck, B, K, a.val.axis l, b.val.axis u,
    pslConjugateOrInverse_equivalence.refl _, hB, hK, mem_range_self l, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact off a b u v h₁ ⟨l, he⟩
  · rw [hz]
    exact mem_range_self _
  · rw [hz]
    exact a.val.isometry.injective.ne h₀.2.1.ne
  · rw [← hq, ← hA, CuspSecant.complement a s l h₀.1 h₀.2.1, ht]
    exact measured L ρ _ _ ha
  · rw [he, ← hB', CuspSecant.complement b u v h₁.1 h₁.2.1, measured L ρ _ _ hb]
    have hval : (CuspAxisTest.cycle P y).val = referenceUnorientedWord B := Quot.sound hB
    rw [← CuspCorner.cycle ρ _ _ hval, length_eq]
  · rw [← hq, ← hA, he]
    exact CuspSecant.join ρ b a u v s l h₁ h₀ he.symm
  · rw [← hq, ← hB']
    exact CuspSecant.join ρ a b s l u v h₀ h₁ he
  have hN := CuspSides.marked ρ E ⟨(a₀), E.simple j⟩ p (Fin.castAdd (k + 1) i)
    (protected_nonzero hs P E i) hw.1 a ha
  obtain ⟨c, hu, hv⟩ := CuspReturning.chamber a b.val.axis b.val.isometry.continuous
    u v h₁.1 h₁.2.2
  refine ⟨a, ha, c, CuspReturning.returning a hN c _ (b.val.axis v) (b.val.axis u)
    ⟨l, he⟩ ?_ hv hu⟩
  change (f₀) ((a₀).deck * K) • b.val.axis u ∈ range a.val.axis
  rw [map_mul, mul_smul, hz]
  exact mem_range_self _

theorem impossible (hs : Stable g p) (hw : Wall i P (a₀)) (ht : t ≤ L i)
    (he : t = physicalLength ((f₀) (a₀).deck)) (hl : LocalMinimum L i ρ (a₀) t)
    (hc : Counter L i ρ t m r y) (hf : First L i ρ t y) : ¬ Bigon L ρ E j m y :=
  fun h => CuspGap.impossible L i ρ E j t m r y hs hw ht hl hc hf
    (configuration L i ρ E j t m y hs hw he h)

end WP.V5.GenuineChildCut.CuspBigon
end
