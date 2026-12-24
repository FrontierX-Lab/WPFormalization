import Papers.WP.Proof.Local.DisjointCarriers.Regluing
import Papers.WP.Proof.Local.ActualCutFillingPrimitive.Converse
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.Weights

/-! The two given ambient primitives themselves lift to the exact canonical
union cut with their original full filling and repetition weights. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

universe u v w uB vB
open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.DisjointCarriers

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.SupportConjugation
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.PrimitiveNetwork
open WP.V5.Stage1.FinitePrimitive WP.V5.CarrierCut WP.V5.CarrierRootedCut
open WP.V5.CutComponentFamily WP.V5.CutFillingPrimitive WP.V5.NSSecond
open WP.V5.Stage1.CarrierSourceExistence
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hcA : CompleteAmbient A} {S : SourceBundle A hcA} (W₀ : ClassicalWPSource S)
  (B : BorderedGeometry.{uB,vB}) (hc : B.surface.domain = univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface))

local instance jointCutDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance jointCutFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

include W₀ h in
/-- The given ambient class is read in the actual cut component whenever
that component is its normalized carrier. All physical repetitions of the
class keep the same weight. -/
theorem actual_child_filling_lift_of_normalized_image {n k : ℕ}
    (β : Fin n ≃ ParabolicCuspClass l.group)
    (κ : Fin k → Classes.Primitive l.group) (hi : Function.Injective κ)
    (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
      (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ e e', e ≠ e' → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ e')))
    (c : Fin (cutData B hc l κ hi hs hd β).components)
    (γ : B.curves.Primitive) (hγ : ¬ SimpleTrace B γ)
    (hImage : (nonsimpleCarrierImage B hc l γ hγ).val =
      (pieceAt B hc l κ hi hs hd β c).point '' intrinsicInterior (pieceAt B hc l κ hi hs hd β c).model) :
    let Q := pieceAt B hc l κ hi hs hd β c
    ∃! α : Q.model.curves.Primitive, Q.primitiveProjection α = γ ∧
      FullFilling Q.model Q.boundary α ∧
      ∀ f T, primitiveWeight Q.model f T α = primitiveWeight B f T γ := by
  let Q := pieceAt B hc l κ hi hs hd β c
  let P := actualNonsimpleSupport B hc l γ hγ
  have hMin : MinimalCarrierImage B γ (Q.point '' intrinsicInterior Q.model) := by
    rw [← hImage]
    refine ⟨P.contains γ (Finset.mem_singleton_self γ),?_⟩
    intro C hR hB hContain
    exact P.minimal C hR hB (fun d hd => (Finset.mem_singleton.mp hd).symm ▸ hContain)
  obtain ⟨α,hα⟩ := Q.lift_interior γ hMin.1
  let F := MarkedCut.orderedCut l.group κ
  let z := componentPoint B hc l κ hi hs hd β c
  have hz : z ∈ cutOpen l.group F := GlobalFactory.lift_mem l.group F _
  have hEquiv := sourcePiece_fullFilling_iff_minimum B hc l F
    (MarkedCut.orderedCut_simple l.group κ hs) (MarkedCut.orderedCut_disjoint l.group κ hd) z hz W₀ h α
  have hFilling : FullFilling Q.model Q.boundary α := by
    apply hEquiv.mpr
    change ¬ SimpleTrace B (Q.primitiveProjection α) ∧
      MinimalCarrierImage B (Q.primitiveProjection α) (Q.point '' intrinsicInterior Q.model)
    rw [hα]
    exact ⟨hγ,hMin⟩
  refine ⟨α,⟨hα,hFilling,?_⟩,?_⟩
  · intro f T
    have hLength : Q.model.curves.length α = B.curves.length γ := by
      rw [← Q.length_preserved α,hα]
    change primitiveWeight Q.model f T α = primitiveWeight B f T γ
    unfold primitiveWeight
    rw [hLength]
  · intro α' hα'
    let hSimple := MarkedCut.orderedCut_simple l.group κ hs
    let hDisjoint := MarkedCut.orderedCut_disjoint l.group κ hd
    have hNS : ¬ SimpleTrace B (Q.primitiveProjection α) := hα.symm ▸ hγ
    have hNS' : ¬ SimpleTrace B (Q.primitiveProjection α') := hα'.1.symm ▸ hγ
    have hA := sourcePiece_nonsimple_interior B hc l F hSimple hDisjoint z hz α hNS
    have hB := sourcePiece_nonsimple_interior B hc l F hSimple hDisjoint z hz α' hNS'
    exact sourcePiece_projection_injOn_interior B hc l F hSimple hDisjoint z hz hB hA
      (hα'.1.trans hα.symm)

include W₀ h in
/-- The exact same two ordered ambient primitive classes are full-filling
in the two roots of the original canonical union cut. The full signed
root weight is the product of their original repetition weights. -/
theorem actual_pair_exact_filled_union_cut {n : ℕ} (β : Fin n ≃ ParabolicCuspClass l.group)
    (γ δ : B.curves.Primitive) (hγ : ¬ SimpleTrace B γ) (hδ : ¬ SimpleTrace B δ)
    (hTraces : Disjoint (B.curves.trace γ) (B.curves.trace δ)) :
    let SP := originalSupportingPieces B hc l
    let Y := nonsimpleCarrierImage B hc l γ hγ
    let Z := nonsimpleCarrierImage B hc l δ hδ
    let hYZ := actual_nonsimple_carrier_images_disjoint B hc l γ δ hγ hδ hTraces
    let U := boundaryCatalogue B (normalizedPiece B hc l SP Y)
    let V := boundaryCatalogue B (normalizedPiece B hc l SP Z)
    let F := U ∪ V
    let κ := nativeEdges B hc l F
    let hi := nativeEdges_injective B hc l F
    let hs := nativeEdges_simple B hc l F (disjoint_carrier_union_catalogue_simple B hc l SP SP Y Z)
    let hd := nativeEdges_disjoint B hc l F (fun a ha b hb hab =>
      disjoint_carrier_union_catalogue_disjoint B hc l SP SP Y Z hYZ a b ha hb hab)
    let D := cutData B hc l κ hi hs hd β
    let Q := pieceAt B hc l κ hi hs hd β
    Disjoint Y.val Z.val ∧
      (∀ a ∈ U, a ∉ V → Disjoint (B.curves.trace a) (closure Z.val)) ∧
      (∀ a ∈ V, a ∉ U → Disjoint (B.curves.trace a) (closure Y.val)) ∧
      (∀ a : Fin D.components, WP.Stable (D.genus a) (D.boundaryCount a)) ∧
      D.ConnectedWithin Finset.univ ∧
      ∃ c d : Fin D.components, c ≠ d ∧
        Y.val = (Q c).point '' intrinsicInterior (Q c).model ∧
        Z.val = (Q d).point '' intrinsicInterior (Q d).model ∧
        (∀ e : Fin F.card, ∃ b : Fin 2, D.edgeVertex (e,b) = c ∨ D.edgeVertex (e,b) = d) ∧
        (∀ e : Fin F.card, sourceCurve B hc l κ e ∈ U ∩ V ↔
          ∃ b b' : Fin 2, b ≠ b' ∧ D.edgeVertex (e,b) = c ∧ D.edgeVertex (e,b') = d) ∧
        ∃ (α : (Q c).model.curves.Primitive) (ε : (Q d).model.curves.Primitive),
          (Q c).primitiveProjection α = γ ∧ (Q d).primitiveProjection ε = δ ∧
          FullFilling (Q c).model (Q c).boundary α ∧ FullFilling (Q d).model (Q d).boundary ε ∧
          ∀ f q T U', primitiveWeight (Q c).model f T α * primitiveWeight (Q d).model q U' ε =
            primitiveWeight B f T γ * primitiveWeight B q U' δ := by
  intro SP Y Z hYZ U V F κ hi hs hd D Q
  obtain ⟨hDisj,hU,hV,hStable,hConn,c,d,hcd,hY,hZ,hEdges,hSeams⟩ :=
    actual_nonsimple_pair_joint_cut B hc l β γ δ hγ hδ hTraces
  obtain ⟨α,⟨hα,hFillα,hWeightα⟩,_⟩ :=
    actual_child_filling_lift_of_normalized_image W₀ B hc h l β κ hi hs hd c γ hγ hY
  obtain ⟨ε,⟨hε,hFillε,hWeightε⟩,_⟩ :=
    actual_child_filling_lift_of_normalized_image W₀ B hc h l β κ hi hs hd d δ hδ hZ
  refine ⟨hDisj,hU,hV,hStable,hConn,c,d,hcd,hY,hZ,hEdges,hSeams,α,ε,hα,hε,hFillα,hFillε,?_⟩
  intro f q T U'
  exact congrArg₂ (· * ·) (hWeightα f T) (hWeightε q U')

include W₀ h in
/-- The reverse regluing recovers the whole original union cut exactly
when every sewn edge touches one of the two prescribed carriers. The
criterion permits loops and seams shared between the two roots. -/
theorem actual_reglued_carriers_recover_exact_union_cut {n k : ℕ}
    (β : Fin n ≃ ParabolicCuspClass l.group)
    (κ : Fin k → Classes.Primitive l.group) (hi : Function.Injective κ)
    (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
      (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ e e', e ≠ e' → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ e')))
    (c d : Fin (cutData B hc l κ hi hs hd β).components) (hcd : c ≠ d)
    (α : (pieceAt B hc l κ hi hs hd β c).model.curves.Primitive)
    (ε : (pieceAt B hc l κ hi hs hd β d).model.curves.Primitive)
    (hα : FullFilling (pieceAt B hc l κ hi hs hd β c).model (pieceAt B hc l κ hi hs hd β c).boundary α)
    (hε : FullFilling (pieceAt B hc l κ hi hs hd β d).model (pieceAt B hc l κ hi hs hd β d).boundary ε) :
    let D := cutData B hc l κ hi hs hd β
    let SP := originalSupportingPieces B hc l
    let γ := (pieceAt B hc l κ hi hs hd β c).primitiveProjection α
    let δ := (pieceAt B hc l κ hi hs hd β d).primitiveProjection ε
    ∃ (hγ : ¬ SimpleTrace B γ) (hδ : ¬ SimpleTrace B δ),
      let U := boundaryCatalogue B (normalizedPiece B hc l SP (nonsimpleCarrierImage B hc l γ hγ))
      let V := boundaryCatalogue B (normalizedPiece B hc l SP (nonsimpleCarrierImage B hc l δ hδ))
      U ∪ V = Finset.univ.image (sourceCurve B hc l κ) ↔
        ∀ e, ∃ b : Fin 2, D.edgeVertex (e,b) = c ∨ D.edgeVertex (e,b) = d := by
  intro D SP γ δ
  obtain ⟨hγ,hδ,hY,hZ,_hDisjoint⟩ := actual_joint_cut_filled_children_recover_carriers
    W₀ B hc h l β κ hi hs hd c d hcd α ε hα hε
  refine ⟨hγ,hδ,?_⟩
  intro U V
  let Q := pieceAt B hc l κ hi hs hd β
  have hCat (Y : CarrierImage B hc SP) (i : Fin D.components)
      (hImage : Y.val = (Q i).point '' intrinsicInterior (Q i).model) :
      boundaryCatalogue B (normalizedPiece B hc l SP Y) = boundaryCatalogue B (Q i) :=
    boundaryCatalogue_image_eq B hc l _ _ (normalizedRegion B hc l SP Y)
      (pieceAt_region B hc l κ hi hs hd β i) (normalizedBoundary B hc l SP Y)
      (pieceAt_boundaryData B hc l κ hi hs hd β i) ((normalized_image B hc l SP Y).trans hImage)
  have hInc (i : Fin D.components) (e : Fin k) :
      sourceCurve B hc l κ e ∈ boundaryCatalogue B (Q i) ↔ ∃ b : Fin 2, D.edgeVertex (e,b) = i :=
    actual_child_boundary_iff_edge_incidence B hc l β κ hi hs hd (Q i)
      (pieceAt_region B hc l κ hi hs hd β i) (pieceAt_boundaryData B hc l κ hi hs hd β i) i rfl e
  have hSubset (i : Fin D.components) :
      boundaryCatalogue B (Q i) ⊆ Finset.univ.image (sourceCurve B hc l κ) := by
    intro a ha
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp ha
    refine Finset.mem_image.mpr ⟨(halfSideEquiv B hc l κ hi hs hd β i j).val.1,Finset.mem_univ _,?_⟩
    exact (boundary_eq B hc l κ hi hs hd β i j).symm.trans hj
  have hu : U = boundaryCatalogue B (Q c) := hCat (nonsimpleCarrierImage B hc l γ hγ) c hY
  have hv : V = boundaryCatalogue B (Q d) := hCat (nonsimpleCarrierImage B hc l δ hδ) d hZ
  rw [hu,hv]
  constructor
  · intro hEq e
    have he : sourceCurve B hc l κ e ∈ Finset.univ.image (sourceCurve B hc l κ) :=
      Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩
    rw [← hEq,Finset.mem_union,hInc,hInc] at he
    rcases he with ⟨b,hb⟩ | ⟨b,hb⟩
    · exact ⟨b,Or.inl hb⟩
    · exact ⟨b,Or.inr hb⟩
  · intro hCover
    apply Finset.Subset.antisymm
    · exact Finset.union_subset (hSubset c) (hSubset d)
    · intro a ha
      obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp ha
      rw [Finset.mem_union,hInc,hInc]
      rcases hCover e with ⟨b,hb | hb⟩
      · exact Or.inl ⟨b,hb⟩
      · exact Or.inr ⟨b,hb⟩

end WP.V5.Stage1.DisjointCarriers
