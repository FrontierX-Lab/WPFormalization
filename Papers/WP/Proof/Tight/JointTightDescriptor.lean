import Papers.WP.Proof.Tight.JointTightSeparation
import Papers.WP.Proof.RandomGeometry.CutBoundaryProduct

/-! A geometric labelled cut with any number of protected labels. The
mapping class group preserves each peripheral class, so capping the
remaining labels does not depend on the chart used to track the sides. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightDescriptor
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

variable {g p n k : ℕ}

lemma single (D : MulticurveCutData p k) (c : Fin D.components) (hg : Stable g p)
    (he : (∑ c, D.genus c) + k + 1 = g + D.components) (hq : ¬2 ≤ D.components) :
    Stable (D.genus c) (D.boundaryCount c) := by
  have h1 : D.components = 1 := by
    have := c.isLt
    omega
  have hs (f : Fin D.components → ℕ) : ∑ i, f i = f c := by
    apply Fintype.sum_eq_single c
    intro i hi
    exact (hi (Fin.ext (by omega))).elim
  have hb := D.sum_boundaryCount
  rw [hs] at hb he
  unfold Stable at hg ⊢
  omega

section Words
variable {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val (p + n)}

def Valid (P : PeripheralSystem R.val (p + n)) (u : Fin k → PSLAxis R.val) : Prop :=
  (∀ i, word P p (u i).deck ≠ word P p 1) ∧
  Injective (fun i => word P p (u i).deck) ∧
  ∀ i (b : Fin p), word P p (u i).deck ≠ word P p (P.generator (b.castAdd n))

lemma label (a : PeripheralRelabelling P 1) (i : Fin (p + n)) :
    word P p (a.deck (P.generator i)) = word P p (P.generator i) :=
  Quot.sound (Or.inl (pslConjugateOrInverse_equivalence.symm (a.peripheral i)))

lemma caps (a : PeripheralRelabelling P 1) (b c : Deck R.val)
    (h : word P p b = word P p c) :
    word P p (a.deck b) = word P p (a.deck c) := by
  apply CuspTransfer.descend a.deck.toMonoidHom p p
    (a := referenceUnorientedWord b) (b := referenceUnorientedWord c) _ h
  intro i hi
  exact (label a i).trans ((word_one P p _).mpr (Subgroup.subset_normalClosure ⟨i, hi, rfl⟩))

lemma transport {M : GeometricMarkingGroup P} (u v : Fin k → PSLAxis R.val)
    (hh : Valid P v) (ho : (fun i => referenceWordClass (v i).deck) ∈
      MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (u i).deck)) :
    Valid P u := by
  obtain ⟨z, hz⟩ := ho
  let _ := M.inner_normal
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective z
  have hm : mappingClassOf P M f = z := hf
  have ha := (M.geometric_mem f.val).mp f.property
  obtain ⟨F, hF, hE⟩ := ha.2
  let a : PeripheralRelabelling P 1 :=
    { deck := f.val
      peripheral := fun i => by
        obtain ⟨b, hb⟩ := ha.1 i
        exact ⟨b, Or.inl hb⟩
      lift := F
      lift_isotopy := hF
      lift_equivariant := hE }
  have hcap (i) : word P p (v i).deck = word P p (a.deck (u i).deck) := by
    have hw : referenceWordClass (f.val (u i).deck) = referenceWordClass (v i).deck := by
      rw [← markingClassOf_referenceWordClass M f (u i).deck, hm]
      exact congrFun hz i
    exact Quot.sound (Or.inl ((referenceWordClass_eq_iff _ _).mp hw.symm))
  refine ⟨?_, ?_, ?_⟩
  · intro i he
    have h := caps a _ _ he
    rw [map_one] at h
    exact hh.1 i ((hcap i).trans h)
  · intro i j he
    exact hh.2.1 ((hcap i).trans ((caps a _ _ he).trans (hcap j).symm))
  intro i b he
  exact hh.2.2 i b ((hcap i).trans ((caps a _ _ he).trans (label a _)))

end Words

variable (hg : Stable g (p + n))
local notation "S₀" => (W₀).typeData g (p + n) hg
local notation "P₀" => (S₀).referencePeripheral
local notation "R₀" => (S₀).reference
local notation "l₀" => classicalLift (Deck (R₀).val) (R₀).val.property.2
local notation "A₀" => fun _ : Fin (p + n) => (0 : ℝ)

def diagram (u : Fin k → PSLAxis (R₀).val) (hu : IsSimpleCut (R₀).val u) :
    MulticurveCutData (p + n) k :=
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  CuspAdapted.diagram (l₀) (P₀) u hu

set_option maxHeartbeats 1300000 in
-- The canonical lift gives a finite-area marked surface.
theorem topological (u : Fin k → PSLAxis (R₀).val) (hu : IsSimpleCut (R₀).val u) :
    let D := diagram hg u hu
    (∀ c, Stable (D.genus c) (D.boundaryCount c)) ∧ D.ConnectedWithin Finset.univ ∧
      (∑ c, D.genus c) + k + 1 = g + D.components := by
  let l := l₀
  let _ : DiscreteTopology l.group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  let H := prescribedNativeTuple_simple_disjoint (R₀).val l u hu
  let κ := prescribedNativeTuple (R₀).val l u
  let hf := actual_reference_native_finite_area (R₀) l
  let β := peripheralCuspClassEquiv (R₀).val l (P₀)
  have ht := actual_reference_geometricGenus (R₀) l hf (P₀) (S₀).pants
  have he := cut_euler l.group κ H.1 H.2.1 H.2.2 hf β
  rw [CompleteFiniteType.completeBorderedGeometry_genus, ht] at he
  exact ⟨native_marked_vertex_stable l.group κ H.1 H.2.1 H.2.2 hf β,
    cut_connected l.group κ H.1 H.2.1 H.2.2 hf β, he⟩

set_option maxHeartbeats 3500000 in
-- The chart uses a pants-adapted representative of the same labelled orbit.
set_option maxRecDepth 7000 in
-- Its component groups retain the original peripheral words.
theorem sides (u : Fin k → PSLAxis (R₀).val) (hu : IsSimpleCut (R₀).val u)
    (hv : Valid (P₀) u) (c : Fin (diagram hg u hu).components)
    (hq : 2 ≤ (diagram hg u hu).components) :
    let D := diagram hg u hu
    ∃ (v : Fin k → PSLAxis (R₀).val) (S : CofiniteSurfaceGroup)
      (Q : PeripheralSystem S.val (D.boundaryCount c)) (j : Deck S.val →* Deck (R₀).val),
      Valid (P₀) v ∧ CuspTag.Side (P₀) v D c Q j ∧ Nonempty (ReferencePants S Q (D.genus c)) := by
  let _ : DiscreteTopology (l₀).group :=
    classicalLift_discrete (Deck (R₀).val) (R₀).val.property.2
  let _ : IsCancelSMul (l₀).group ℍ :=
    classicalLift_free (Deck (R₀).val) (R₀).val.property.2
  let D := diagram hg u hu
  obtain ⟨st, hc, he⟩ := topological hg u hu
  obtain ⟨s, _⟩ := TightStable.outbound D c hc hq
  obtain ⟨S, _⟩ := exists_actual_canonical_positive_WP_bordered_slices
    jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
  let b : LengthFace (p + n) {r | (A₀) r = 0} :=
    ⟨(A₀), fun _ => ⟨fun h => h, fun h => (h rfl).elim⟩⟩
  obtain ⟨E, C, j, F, ι, hSide, hCut, _⟩ :=
    TightUnfold.disintegration W₀ S D st hg s.val.1 hc he (l₀) b
  have hi : Nonempty ((CuspAdapted.diagram (l₀) (P₀) (E.axis ∘ j)
      (CuspAdapted.simple E j)).Isomorphism D) := by
    rw [CuspAdapted.diagram_eq]
    exact hCut
  obtain ⟨I⟩ := hi
  have hor := (marked_ordered_descriptor_iff_orbit W₀ (S₀) (l₀) (E.axis ∘ j)
    (CuspAdapted.simple E j) D I (fun i => referenceWordClass (u i).deck)).mp
    ⟨u, hu, fun _ => rfl, ⟨MulticurveCutData.Isomorphism.refl D⟩⟩
  let T := (W₀).typeData _ _ (st c)
  exact ⟨E.axis ∘ j, T.reference, T.referencePeripheral, ι c,
    transport _ u hv hor, hSide c, ⟨T.pants⟩⟩

end WP.V5.GenuineChildCut.TightDescriptor
end
