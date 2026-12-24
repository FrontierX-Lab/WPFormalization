import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualSingletonPlanarTransport
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricMarkingPantsImage

/-! The planar label subset is an intrinsic predicate on an original
unoriented primitive word. It is unchanged under genuine geometric re-marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Local.WPSource WP.V5.BoundaryRelabelProposal WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedSource (pslConjugateOrInverse_map)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.Geometry.HyperbolicModel.Axial.Classification

variable {R : CofiniteSurfaceGroup} {g n : ℕ} (P : PeripheralSystem R.val n)
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

/-- A primitive reference word bounds the indicated literal labelled
planar side of its own original physical singleton cut. -/
def referencePlanarLabels (q : ReferenceWordClass R.val) (S : Finset (Fin n)) : Prop :=
  ∃ (a : PSLAxis R.val) (hs : IsSimpleCut R.val (fun _ : Fin 1 => a)),
    referenceWordClass a.deck = q ∧ (originalSingletonCutData P l a hs).PlanarSide 0 S

/-- Any simple physical representative of the same unoriented reference
word returns exactly the original planar labels. -/
theorem referencePlanarLabels_iff_actual_cut
    (a : PSLAxis R.val) (hs : IsSimpleCut R.val (fun _ : Fin 1 => a)) (S : Finset (Fin n)) :
    referencePlanarLabels P l (referenceWordClass a.deck) S ↔
      (originalSingletonCutData P l a hs).PlanarSide 0 S := by
  constructor
  · rintro ⟨b,hb,hClass,hPlanar⟩
    rwa [originalSingletonCutData_eq_of_referenceWordClass P l b a hb hs hClass] at hPlanar
  · exact fun h => ⟨a,hs,rfl,h⟩

private theorem original_geometric_marking_parabolic (e : MulAut (Deck R.val))
    (he : GeometricMarkingChange P e) (d : Deck R.val) (hd : IsParabolicPSL (d : PSL2)) :
    IsParabolicPSL (e d : PSL2) := by
  obtain ⟨i,b,j,hj,hb⟩ := (P.complete d).mp hd
  obtain ⟨c,hc⟩ := he.1 i
  refine (P.complete (e d)).mpr ⟨i,e b*c,j,hj,?_⟩
  rw [hb,map_mul,map_mul,map_inv,map_zpow,hc,conj_zpow]
  group

private theorem referencePlanarLabels_geometric_marking_forward
    (e : MulAut (Deck R.val)) (he : GeometricMarkingChange P e)
    (d : Deck R.val) (S : Finset (Fin n))
    (h : referencePlanarLabels P l (referenceWordClass d) S) :
    referencePlanarLabels P l (referenceWordClass (e d)) S := by
  obtain ⟨a,ha,hClass,hPlanar⟩ := h
  have hBack := geometricMarkingChange_inv P he
  obtain ⟨hC,F,hF,hAct⟩ := he
  have hAx₀ : IsAxial (a.deck : PSL2) :=
    ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hNe₀ : (a.deck : PSL2) ≠ 1 := axial_ne_one hAx₀
  have hNe₁ : (e a.deck : PSL2) ≠ 1 := fun h =>
    hNe₀ (congrArg Subtype.val (e.injective ((Subtype.ext h).trans e.map_one.symm)))
  have hAx : IsAxial (e a.deck : PSL2) := by
    by_contra hNot
    have hPar := (parabolic_iff_not_axial_of_deck R.val _ (e a.deck).property hNe₁).mpr hNot
    have hInv := original_geometric_marking_parabolic P e.symm hBack (e a.deck) hPar
    change IsParabolicPSL (e.symm (e a.deck) : PSL2) at hInv
    rw [e.symm_apply_apply] at hInv
    exact ((parabolic_iff_not_axial_of_deck R.val _ a.deck.property hNe₀).mp hInv) hAx₀
  obtain ⟨b,hbWord,hb⟩ := exists_geometrically_transported_simple_axes R.val R.val
    (fun _ : Fin 1 => a) ha e F hAct (fun _ => hAx)
  refine ⟨b 0,⟨fun _ => hb.1 0,fun i j h => (h (Subsingleton.elim i j)).elim⟩,?_,?_⟩
  · rw [hbWord 0,referenceWordClass_eq_iff]
    exact pslConjugateOrInverse_map e ((referenceWordClass_eq_iff _ _).mp hClass)
  · exact (original_singleton_planarSide_transport P P l l a (b 0) ha
      ⟨fun _ => hb.1 0,fun i j h => (h (Subsingleton.elim i j)).elim⟩
      e (hbWord 0) F hF hAct hC S).mp hPlanar

/-- Original physical planar labels do not depend on the geometric marking. -/
theorem referencePlanarLabels_geometric_marking
    (e : MulAut (Deck R.val)) (he : GeometricMarkingChange P e)
    (d : Deck R.val) (S : Finset (Fin n)) :
    referencePlanarLabels P l (referenceWordClass (e d)) S ↔
      referencePlanarLabels P l (referenceWordClass d) S := by
  constructor
  · intro h
    simpa only [e.symm_apply_apply] using referencePlanarLabels_geometric_marking_forward P l
      e.symm (geometricMarkingChange_inv P he) (e d) S h
  · exact referencePlanarLabels_geometric_marking_forward P l e he d S

/-- For positive genus this option returns the unique actual planar label
set when it exists. The option is empty in genus zero. -/
def originalReferencePlanarSide (g : ℕ) (q : ReferenceWordClass R.val) :
    Option (Finset (Fin n)) := by
  classical
  exact if h : 0 < g ∧ ∃ S, referencePlanarLabels P l q S
    then some (Classical.choose h.2) else none

/-- The actual label option tests exactly the original singleton planar
predicate in positive genus. Every returned label set has at least two cusps. -/
theorem originalReferencePlanarSide_spec
    (D : ReferencePants R P g) (q : ReferenceWordClass R.val) (S : Finset (Fin n)) :
    (originalReferencePlanarSide P l g q = some S ↔
      0 < g ∧ referencePlanarLabels P l q S) ∧
      (originalReferencePlanarSide P l g q = some S → 2 ≤ S.card) := by
  have hUnique (A B : Finset (Fin n)) (hA : referencePlanarLabels P l q A)
      (hB : referencePlanarLabels P l q B) (hg : 0 < g) : A = B := by
    obtain ⟨a,ha,he,hPlanar⟩ := hA
    rw [← he,referencePlanarLabels_iff_actual_cut P l a ha] at hB
    exact (actual_original_singleton_planarSide_labels P l D hg a ha).2 A B hPlanar hB
  have hIff : originalReferencePlanarSide P l g q = some S ↔
      0 < g ∧ referencePlanarLabels P l q S := by
    unfold originalReferencePlanarSide
    split_ifs with h
    · let A := Classical.choose h.2
      have hA : referencePlanarLabels P l q A := Classical.choose_spec h.2
      change some A = some S ↔ 0 < g ∧ referencePlanarLabels P l q S
      constructor
      · intro he
        have hAS : A = S := Option.some.inj he
        exact ⟨h.1,hAS ▸ hA⟩
      · exact fun hS => congrArg some (hUnique A S hA hS.2 h.1)
    · constructor
      · simp
      · exact fun hS => (h ⟨hS.1,S,hS.2⟩).elim
  refine ⟨hIff,fun h => ?_⟩
  obtain ⟨hg,a,ha,_,hS⟩ := hIff.mp h
  exact (actual_original_singleton_planarSide_labels P l D hg a ha).1 S hS

end WP.V5.GenuineChildCut
