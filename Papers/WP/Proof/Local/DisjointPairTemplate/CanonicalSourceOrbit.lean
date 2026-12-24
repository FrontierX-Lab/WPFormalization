import Papers.WP.Proof.Local.DisjointPairTemplate.SourceOrbit
import Papers.WP.Proof.Geometry.CoherentSL.SourceWithLift
import Papers.WP.Proof.Local.DisjointCarriers.CanonicalCarrierInterior

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set
open scoped Classical MatrixGroups UpperHalfPlane BigOperators

namespace WP.V5.Stage1.DisjointTemplate

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation
open WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.FinitePrimitive
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

private def frontierPrimitiveSet (B : BorderedGeometry.{u, v})
    (K : Set B.surface.Point) : Set B.curves.Primitive :=
  {a | B.curves.trace a ⊆ frontier K}

/-- The geodesic classes whose traces lie in the original ambient frontier. -/
def frontierPrimitiveCatalogue (B : BorderedGeometry.{u, v})
    (K : Set B.surface.Point) : Finset B.curves.Primitive := by
  classical
  exact if h : (frontierPrimitiveSet B K).Finite then h.toFinset else ∅

private theorem frontierPrimitiveCatalogue_eq_normalized
    (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
    (l : SL2Lift (sourceDeck B.surface)) (SP : SupportingPieceClassics B hc)
    (Y : CarrierImage B hc SP) :
    frontierPrimitiveCatalogue B Y.val = boundaryCatalogue B (normalizedPiece B hc l SP Y) := by
  classical
  let Q := normalizedPiece B hc l SP Y
  let F := boundaryCatalogue B Q
  have hFront : frontier Y.val = carrier B F := by
    rw [← normalized_image B hc l SP Y]
    exact WP.V5.PreassignedCut.boundaryCatalogue_frontier B Q (normalizedRegion B hc l SP Y)
  have hSet : frontierPrimitiveSet B Y.val = ↑F := by
    ext a
    change B.curves.trace a ⊆ frontier Y.val ↔ a ∈ F
    rw [hFront]
    constructor
    · intro ha
      exact WP.V5.PreassignedCut.source_primitive_mem_cut B hc l F
        (boundaryCatalogue_simple B Q)
        (fun a ha b hb hab => boundaryCatalogue_disjoint B Q
          (normalizedBoundary B hc l SP Y) a b ha hb hab) a ha
    · intro ha p hp
      exact mem_iUnion₂.mpr ⟨a, ha, hp⟩
  have hFinite : (frontierPrimitiveSet B Y.val).Finite := by
    rw [hSet]
    exact Finset.finite_toSet _
  unfold frontierPrimitiveCatalogue
  rw [dite_eq_left hFinite]
  ext a
  simp only [Set.Finite.mem_toFinset, hSet, Finset.mem_coe] <;> rfl

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (T : MulticurveTopology.{u, v, w, z} G H) (hc : CompleteAmbient A)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
  (h : ∃ σ : sourceDeck (A.model g n X).surface →* SL(2, ℝ),
    ∀ a : sourceDeck (A.model g n X).surface,
      (QuotientGroup.mk (σ a) : PSL2) = (a : PSL2))

local instance :
    DiscreteTopology (liftFromExistence (sourceDeck (A.model g n X).surface) h).group :=
  source_lift_discrete (A.model g n X).surface _

local instance :
    IsCancelSMul (liftFromExistence (sourceDeck (A.model g n X).surface) h).group ℍ :=
  source_lift_free (A.model g n X).surface _

variable (β : Fin n ≃
    ParabolicCuspClass (liftFromExistence (sourceDeck (A.model g n X).surface) h).group)
  (SP SQ : SupportingPieceClassics (A.model g n X) (hc g n X))

/-- The two original frontiers determine the unique numerical catalogue.
The ordinary coherent homomorphism existence gives the same original choice
of lift, and the witnesses certify the same geometric cut. -/
theorem source_disjoint_pair_unique_cut_catalogue_of_coherent_hom
    (Y : CarrierImage (A.model g n X) (hc g n X) SP)
    (Z : CarrierImage (A.model g n X) (hc g n X) SQ)
    (hYZ : Disjoint Y.val Z.val) :
    let B := A.model g n X
    let l := liftFromExistence (sourceDeck B.surface) h
    let F := frontierPrimitiveCatalogue B Y.val ∪ frontierPrimitiveCatalogue B Z.val
    let κ := nativeEdges B (hc g n X) l F
    let hi := nativeEdges_injective B (hc g n X) l F
    ∃ (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
        (Ico 0 (Classes.length l.group (κ e))))
      (hd : ∀ e e', e ≠ e' → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ e'))),
      let D := cutData B (hc g n X) l κ hi hs hd β
      ∃! o : T.Orbit g n F.card, Nonempty (D.Isomorphism (T.cut o)) := by
  let B := A.model g n X
  let hc' := hc g n X
  let l := liftFromExistence (sourceDeck B.surface) h
  dsimp only
  rw [frontierPrimitiveCatalogue_eq_normalized B hc' l SP Y,
    frontierPrimitiveCatalogue_eq_normalized B hc' l SQ Z]
  let F := boundaryCatalogue B (normalizedPiece B hc' l SP Y) ∪
    boundaryCatalogue B (normalizedPiece B hc' l SQ Z)
  let hSimple := nativeEdges_simple B hc' l F
    (disjoint_carrier_union_catalogue_simple B hc' l SP SQ Y Z)
  let hDisjoint := nativeEdges_disjoint B hc' l F (fun a ha b hb hab =>
    disjoint_carrier_union_catalogue_disjoint B hc' l SP SQ Y Z hYZ a b ha hb hab)
  let κ := nativeEdges B hc' l F
  let hi := nativeEdges_injective B hc' l F
  let D := cutData B hc' l κ hi hSimple hDisjoint β
  have hEuler := cut_euler B hc' l κ hi hSimple hDisjoint β
    (A.topology g n X).2 (A.cusped g n X)
  have hEuler' : (∑ c : Fin D.components, D.genus c) + F.card + 1 = g + D.components :=
    hEuler.trans (congrArg (fun a : ℕ => a + D.components) (A.topology g n X).1)
  let hOrbit := T.cut_realizes D (cut_stable B hc' l κ hi hSimple hDisjoint β)
    (cut_connected B hc' l κ hi hSimple hDisjoint β) hEuler'
  refine ⟨hSimple, hDisjoint, hOrbit.choose, hOrbit.choose_spec, ?_⟩
  intro p hp
  exact T.cut_classifies p hOrbit.choose ⟨hp.some.symm.trans hOrbit.choose_spec.some⟩

end WP.V5.Stage1.DisjointTemplate
