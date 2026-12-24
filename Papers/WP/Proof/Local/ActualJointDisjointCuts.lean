import Papers.WP.Proof.Local.DisjointCarriers.CanonicalFilledJointCut
import Papers.WP.Proof.Local.DisjointCarriers.CanonicalPrescribedFilledPair
import Papers.WP.Proof.Spectral.Huang.RecordSource.CanonicalTypedCarrierIntegrals
import Papers.WP.Proof.Spectral.ActualJointEnergyTail

/-! Disjoint normalized interiors and exact regluing on a labelled WP surface. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic (jointTheory)
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "H₀" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀
local notation "A₀" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC₀" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "B₀" => actual_wp_source_bundle_of_cohomological_comparison I₀ h₀
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose
local notation "K₀" => actualCanonicalWPCuts I₀ h₀
local notation "R₀" => actualCanonicalWPRestriction I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀

universe uB vB
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators ENNReal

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

variable (B : BorderedGeometry.{uB, vB}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

local instance observedJointCutDiscrete : DiscreteTopology l.group := source_lift_discrete
  B.surface l
local instance observedJointCutFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l

open Classical in
include h in
theorem joint_canonical_pair_exact_filled_union_cut {n : ℕ} (β : Fin n ≃ ParabolicCuspClass
  l.group)
    (γ δ : B.curves.Primitive) (hγ : ¬ SimpleTrace B γ) (hδ : ¬ SimpleTrace B δ)
    (hTraces : Disjoint (B.curves.trace γ) (B.curves.trace δ)) :
    let Y := canonicalCarrierInterior B γ
    let Z := canonicalCarrierInterior B δ
    let U := canonicalCarrierBoundaryCatalogue B γ
    let V := canonicalCarrierBoundaryCatalogue B δ
    let F := U ∪ V
    let κ := nativeEdges B hc l F
    let hi := nativeEdges_injective B hc l F
    ∃ (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ
      e)).axis)
        (Ico 0 (Classes.length l.group (κ e))))
      (hd : ∀ e e', e ≠ e' → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ
        e'))),
      let D := cutData B hc l κ hi hs hd β
      let Q := pieceAt B hc l κ hi hs hd β
      Disjoint Y Z ∧
        (∀ a ∈ U, a ∉ V → Disjoint (B.curves.trace a) (closure Z)) ∧
        (∀ a ∈ V, a ∉ U → Disjoint (B.curves.trace a) (closure Y)) ∧
        (∀ a : Fin D.components, WP.Stable (D.genus a) (D.boundaryCount a)) ∧
        D.ConnectedWithin Finset.univ ∧
        ∃ c d : Fin D.components, c ≠ d ∧
          Y = (Q c).point '' intrinsicInterior (Q c).model ∧
          Z = (Q d).point '' intrinsicInterior (Q d).model ∧
          (∀ e : Fin F.card, ∃ b : Fin 2, D.edgeVertex (e,b) = c ∨ D.edgeVertex (e,b) = d) ∧
          (∀ e : Fin F.card, sourceCurve B hc l κ e ∈ U ∩ V ↔
            ∃ b b' : Fin 2, b ≠ b' ∧ D.edgeVertex (e,b) = c ∧ D.edgeVertex (e,b') = d) ∧
          ∃ (α : (Q c).model.curves.Primitive) (ε : (Q d).model.curves.Primitive),
            (Q c).primitiveProjection α = γ ∧ (Q d).primitiveProjection ε = δ ∧
            FullFilling (Q c).model (Q c).boundary α ∧ FullFilling (Q d).model (Q d).boundary ε ∧
            ∀ f q T U', primitiveWeight (Q c).model f T α * primitiveWeight (Q d).model q U' ε =
              primitiveWeight B f T γ * primitiveWeight B q U' δ :=
  canonical_pair_exact_filled_union_cut W₀ B hc h l β γ δ hγ hδ hTraces

open Classical in
include h in
theorem joint_canonical_reglued_carriers_recover_exact_union_cut {n k : ℕ}
    (β : Fin n ≃ ParabolicCuspClass l.group)
    (κ : Fin k → Classes.Primitive l.group) (hi : Function.Injective κ)
    (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ
      e)).axis)
      (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ e e', e ≠ e' → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ e')))
    (c d : Fin (cutData B hc l κ hi hs hd β).components) (hcd : c ≠ d)
    (α : (pieceAt B hc l κ hi hs hd β c).model.curves.Primitive)
    (ε : (pieceAt B hc l κ hi hs hd β d).model.curves.Primitive)
    (hα : FullFilling (pieceAt B hc l κ hi hs hd β c).model (pieceAt B hc l κ hi hs hd β
      c).boundary α)
    (hε : FullFilling (pieceAt B hc l κ hi hs hd β d).model (pieceAt B hc l κ hi hs hd β
      d).boundary ε) :
    let D := cutData B hc l κ hi hs hd β
    let γ := (pieceAt B hc l κ hi hs hd β c).primitiveProjection α
    let δ := (pieceAt B hc l κ hi hs hd β d).primitiveProjection ε
    ∃ (_hγ : ¬ SimpleTrace B γ) (_hδ : ¬ SimpleTrace B δ),
      let U := canonicalCarrierBoundaryCatalogue B γ
      let V := canonicalCarrierBoundaryCatalogue B δ
      U ∪ V = Finset.univ.image (sourceCurve B hc l κ) ↔
        ∀ e, ∃ b : Fin 2, D.edgeVertex (e,b) = c ∨ D.edgeVertex (e,b) = d :=
  canonical_reglued_carriers_recover_exact_union_cut W₀ B hc h l β κ hi hs hd
    c d hcd α ε hα hε

end WP.V5.Stage1.DisjointCarriers

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.ReindexedCut
open WP.V5.Stage1.PrimitiveCarrier WP.V5.Spectral.NativeCoreConjugacyProof
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.FinitePrimitive WP.V5.CarrierRootedCut
open WP.V5.CarrierCut
open WP.V5.UnmarkedOrbital WP.V5.NSSecond WP.Geometry.HyperbolicCusps

open Classical in
theorem joint_actual_prescribed_filled_pair_regluing_canonical {g n r : ℕ}
    (D : MulticurveCutData n r) (st : ∀ i, Stable (D.genus i) (D.boundaryCount i))
    (W : ℝ) (hg : Stable g n) :
    ∃ β : ∀ X : (G₀).Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group,
      sourceLabelsAgreeWithLift A₀ (AC₀).complete_domain (chosenAmbientWPLift W₀ g n) β W₀ hg ∧
      ∀ (_hConn : D.ConnectedWithin Finset.univ)
    (_hEuler : (∑ i, D.genus i) + r + 1 = g + D.components)
    (x : PositiveLengths r) (_hW : ∀ e, x.val e ≤ W) (_τ : Fin r → ℝ)
    (ρ : ∀ i, PieceRepresentation W₀ D st x.val i)
    (roots : Fin 2 ↪ Fin D.components)
    (B : Fin 2 → BorderedGeometry) (R : ∀ j, BoundaryRealization (B j))
    (_C : ∀ j, CoreCoordinateRealization (B j).surface (BorderedWP.markedImage (ρ (roots j))))
    (α : ∀ j, (B j).curves.Primitive) (_hFill : ∀ j, FullFilling (B j) (R j) (α j)),
    let Y : PieceTuple (G := G₀) D x.val := fun i =>
      ((J₀).typeSource _ _ (st i)).toOriginal _ (cutLengthFace D x i).nonnegative
        (BorderedWP.toModuli (ρ i))
    ∃ (p : PointWithLift (A₀) (AC₀).complete_domain (chosenAmbientWPLift W₀ g n) β D W) (a :
      (descriptorWithLift (A₀) (AC₀).complete_domain (chosenAmbientWPLift W₀ g n) β D W
        p).Isomorphism D)
      (hx : lengthsWithLift (A₀) (AC₀).complete_domain (chosenAmbientWPLift W₀ g n) β D W p = x),
      (∀ c, reindexedIdentificationWithLift (A₀) (AC₀).complete_domain (chosenAmbientWPLift W₀ g
        n) β D W W₀ (J₀) st p a c
        ((hx.symm ▸ Y) (a.vertexEquiv c))) ∧
      let c (j : Fin 2) := a.vertexEquiv.symm (roots j)
      let Q (j : Fin 2) := pieceWithLift (A₀) (AC₀).complete_domain (chosenAmbientWPLift W₀ g n)
        β D W p (c j)
      ∃ I : ∀ j, PantsIsometry (B j) (Q j).model,
        (∀ j, MeasurePreserving (I j).point (B j).surface.area (Q j).model.surface.area) ∧
        (∀ j γ, FullFilling (B j) (R j) γ ↔
          FullFilling (Q j).model (Q j).boundary ((I j).primitive γ)) ∧
        (∀ j f T, primitiveWeight (Q j).model f T ((I j).primitive (α j)) =
          primitiveWeight (B j) f T (α j)) ∧
        let S := (A₀).model g n p.1
        let hcLocal := (AC₀).complete_domain g n p.1
        let l := chosenAmbientWPLift W₀ g n p.1
        let κ := nativeTuple S hcLocal l p.2.val
        let hi := nativeTuple_injective S hcLocal l p.2.val
        let hs := nativeTuple_simple S hcLocal l p.2.val
        let hd := nativeTuple_disjoint S hcLocal l p.2.val
        let E := actualCutRegluingIsometry S hcLocal l (β p.1) κ hi hs hd
        let γ (j : Fin 2) := (Q j).primitiveProjection ((I j).primitive (α j))
        (∀ j f T, primitiveWeight S f T (γ j) = primitiveWeight (B j) f T (α j)) ∧
        ∃ _hγ : ∀ j, ¬ SimpleTrace S (γ j),
          (∀ j, E '' (actualRegluedPiecePoint S hcLocal l (β p.1) κ hi hs hd (c j) ''
            intrinsicInterior (Q j).model) = canonicalCarrierInterior S (γ j)) ∧
          Disjoint (S.curves.trace (γ 0)) (S.curves.trace (γ 1)) ∧
          let U := canonicalCarrierBoundaryCatalogue S (γ 0)
          let V := canonicalCarrierBoundaryCatalogue S (γ 1)
          (U ∪ V = Finset.univ.image (sourceCurve S hcLocal l κ) ↔
            ∀ e, ∃ b : Fin 2, D.edgeVertex (e,b) = roots 0 ∨ D.edgeVertex (e,b) = roots 1) := by
  obtain ⟨β, hβ⟩ := WP.V5.SourceCuspLabels.exists_ambient_source_cusp_labels
    A₀ (AC₀).complete_domain W₀ g n hg
  exact ⟨β, hβ, actual_prescribed_filled_pair_regluing_canonical
    A₀ (AC₀).complete_domain W₀ J₀ D st β W hg hβ⟩

end WP.V5.Stage1.DisjointCarriers
