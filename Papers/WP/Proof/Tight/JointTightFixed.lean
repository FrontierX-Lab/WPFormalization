import Papers.WP.Proof.Tight.JointTightReduce
import Papers.WP.Proof.Tight.JointCuspGuard
import Papers.WP.Proof.Local.CuspLabels.Labels

/-! Detecting fixed vertices before and after filling the free boundaries. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightFixed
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

section Upstairs
variable {Γ : SurfaceGroup} {k : ℕ} (u : Fin k → PSLAxis Γ)

lemma project (i : Fin k) (d : Deck Γ) (c : Vertex Γ u) (h : d • c = c) :
    ∃ z : Vertex Γ (singleton (u i)), d • z = z := by
  let B := singleton (u i)
  have inc : CutTree.cutOpen Γ u ⊆ CutTree.cutOpen Γ B := by
    intro z hz h'
    obtain ⟨_, h⟩ := mem_iUnion.mp h'
    exact hz (mem_iUnion.mpr ⟨i, h⟩)
  obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe c
  let w : CutTree.CutPoint Γ B := ⟨z.val, inc z.property⟩
  let v := ConnectedComponents.mk w
  have hs : CutTree.componentRegion Γ u c ⊆ CutTree.componentRegion Γ B v := by
    rw [componentRegion_eq_componentIn Γ u c z hz, componentRegion_eq_componentIn Γ B v w rfl]
    exact connectedComponentIn_mono _ inc
  have hm : (d : PSL2) • z.val ∈ CutTree.componentRegion Γ u c := by
    refine ⟨(pointMove Γ u d z).property, ?_⟩
    change ConnectedComponents.mk (pointMove Γ u d z) = c
    rw [← componentAction_mk, hz]
    exact h
  exact ⟨v, mem_componentStabilizer_of_point Γ B v d z.val (hs ⟨_, hz⟩) (hs hm)⟩

lemma wall_fixed (hu : IsSimpleCut Γ u) (i : Fin k) : ∃ c : Vertex Γ u, (u i).deck • c = c := by
  let L : LiftedWall Γ u := ⟨(fun z : ℍ => ((1 : Deck Γ) : PSL2) • z) '' range (u i).axis,
    i, 1, rfl⟩
  obtain ⟨c, _, _, hc, _, _⟩ := native_wall_has_adjacent_edge Γ u hu L
  have h := wallStabilizer_fixes_chamber Γ u hu L _
    (primitive_lift_generator_mem_wallStabilizer Γ u L i 1 rfl) c hc
  simp only [one_mul, inv_one, mul_one] at h
  exact ⟨c, h⟩

variable (N : Subgroup (Deck Γ)) [N.Normal]

def Modulo (a : Deck Γ) : Prop := ∃ c : Vertex Γ u, ∃ d ∈ N, d • c = a • c

lemma conjugate {a b : Deck Γ} (h : pslConjugateOrInverse a b)
    (ha : Modulo u N a) : Modulo u N b := by
  obtain ⟨c, d, hd, he⟩ := ha
  obtain ⟨g, h | h⟩ := h
  · exact ⟨g • c, g * d * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ hd g, by
      simp only [h, mul_smul, inv_smul_smul, he]⟩
  refine ⟨g • a • c, g * d⁻¹ * g⁻¹, Subgroup.Normal.conj_mem inferInstance _ (N.inv_mem hd) g, ?_⟩
  simp only [h, mul_smul, inv_smul_smul]
  rw [← he, inv_smul_smul]

omit [N.Normal] in
lemma adjust {a b : Deck Γ} (h : a * b⁻¹ ∈ N)
    (ha : Modulo u N a) : Modulo u N b := by
  obtain ⟨c, d, hd, he⟩ := ha
  refine ⟨c, (a * b⁻¹)⁻¹ * d, N.mul_mem (N.inv_mem h) hd, ?_⟩
  rw [mul_smul, he, mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]

end Upstairs

variable {R : CofiniteSurfaceGroup} {n k g : ℕ} (P : PeripheralSystem R.val n)
    (u : Fin k → PSLAxis R.val) (p : ℕ)
local notation "N₀" => Subgroup.normalClosure (CuspDefect.freeSet P p)

theorem capped (x y : Deck R.val) (he : word P p x = word P p y)
    (hy : ∃ v : Vertex R.val u, y • v = v) : Modulo u (N₀) x := by
  let test : Quot (CuspDefect.relation P p) → Prop := Quot.lift (Modulo u (N₀)) (by
    intro a b h
    apply propext
    rcases h with h | h
    · exact ⟨conjugate u _ h, conjugate u _ (pslConjugateOrInverse_equivalence.symm h)⟩
    have h' : b * a⁻¹ ∈ N₀ := by simpa using (N₀).inv_mem h
    exact ⟨adjust u _ h, adjust u _ h'⟩)
  obtain ⟨v, hv⟩ := hy
  change test (word P p x)
  rw [he]
  exact ⟨v, 1, (N₀).one_mem, (one_smul _ v).trans hv.symm⟩

variable {P} {A : Fin n → ℝ} (ρ : MarkedRepresentation P A)
    (E : ReferencePants R P g) (j : Fin k ↪ Fin (pantsDimension g n))
local notation "G" => markedImage ρ
local notation "e" => markedReferenceDeckEquiv ρ
local notation "U" => E.axis ∘ j
local notation "V" => Vertex R.val (U)

def free : Set (Deck (G)) := (e) '' CuspDefect.freeSet P p

lemma push (d : Deck R.val) (hd : d ∈ N₀) : (e) d ∈ Subgroup.normalClosure (free p ρ) := by
  have h : N₀ ≤ (Subgroup.normalClosure (free p ρ)).comap (e).toMonoidHom := by
    apply Subgroup.normalClosure_le_normal
    intro a ha
    exact Subgroup.subset_normalClosure (mem_image_of_mem (e) ha)
  exact h hd

lemma pull (d : Deck (G)) (hd : d ∈ Subgroup.normalClosure (free p ρ)) :
    (e).symm d ∈ N₀ := by
  have h : Subgroup.normalClosure (free p ρ) ≤ (N₀).comap (e).symm.toMonoidHom := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨x, hx, rfl⟩
    change (e).symm ((e) x) ∈ N₀
    rw [MulEquiv.symm_apply_apply]
    exact Subgroup.subset_normalClosure hx
  exact h hd

theorem disjoint (y : ActualSimpleOriginalCurve R.val) (h : ∃ c : V, y.val.deck • c = c)
    (i : Fin k) :
    Disjoint (pslAxisTrace R.val ((U) i)) (pslAxisTrace R.val y.val) ∨
      pslConjugateOrInverse ((U) i).deck y.val.deck := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨w, hw⟩ := project (U) i y.val.deck c hc
  obtain ⟨b, hb⟩ := CuspGuard.physical ((U) i) w
  have hStab : y.val.deck ∈ FN.componentStabilizer ((U) i) b := by
    change (fun z : ℍ => (y.val.deck : PSL2) • z) '' FN.componentRegion ((U) i) b =
      FN.componentRegion ((U) i) b
    rw [← hb, ← componentRegion_move]
    exact congrArg (CutTree.componentRegion R.val (singleton ((U) i))) hw
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  exact CuspStays.inside l E (j i) b y.val hStab

variable (B : Fin k → PSLAxis (BorderedWP.markedImage ρ))
    (T : Vertex R.val (E.axis ∘ j) ≃ Vertex (BorderedWP.markedImage ρ) B)
    (hT : ∀ d v, T (d • v) = (markedReferenceDeckEquiv ρ d) • T v)

include hT in
lemma back (d : Deck R.val) (h : ∃ c : Vertex (G) B, (e) d • c = c) :
    ∃ v : V, d • v = v := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨v, rfl⟩ := T.surjective c
  exact ⟨v, T.injective ((hT d v).trans hc)⟩

include hT in
lemma fixed : ∀ d ∈ free p ρ, ∃ c : Vertex (G) B, d • c = c := by
  rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩
  exact ⟨_, (hT _ _).symm.trans
    (congrArg T (cuspVertex_fixed R.val (U) P i : P.generator i • _ = _))⟩

include hT in
lemma mod_fixed (x : Deck R.val) (h : Modulo (U) (N₀) x) :
    Modulo B (Subgroup.normalClosure (free p ρ)) ((e) x) := by
  obtain ⟨c, d, hd, he⟩ := h
  exact ⟨T c, (e) d, push p ρ d hd, (hT _ _).symm.trans ((congrArg T he).trans (hT _ _))⟩

end WP.V5.GenuineChildCut.TightFixed
end
