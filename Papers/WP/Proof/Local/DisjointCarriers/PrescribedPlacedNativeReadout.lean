import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedRetwistNativeSides
import Papers.WP.Proof.Local.GenuineCutModuli.NativeArbitraryLiftStandardPair
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativePieceMarking

/-! Read the closed core, named end labels and exact based marking on
the same literal native lift of a developed original graph chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutNielsen WP.V5.Local.CutTree GraphSeam
open WP.V5.ActualCutFibre
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps FiniteCut.PhysicalCuspLabels ConvexDomain
open WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (cut : Fin r → PSLAxis Γ)
  (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
  (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e, 1))
  (C : Fin D.components → Vertex Γ cut)
  (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
  (hGroup : ∀ i, Deck (componentSurface Γ cut (C i)) = (F.nativeAlgebra q).group i)

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "K" => orderedCut l.group κ

variable (hi : Function.Injective (prescribedNativeTuple Γ l cut))
  (hs : ∀ e : Fin r, InjOn (OrbitSurface.projection l.group ∘
    (Classes.representative l.group (prescribedNativeTuple Γ l cut e)).axis)
    (Ico 0 (Classes.length l.group (prescribedNativeTuple Γ l cut e))))
  (hd : ∀ e f : Fin r, e ≠ f → Disjoint
    (Classes.trace l.group (prescribedNativeTuple Γ l cut e))
    (Classes.trace l.group (prescribedNativeTuple Γ l cut f)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "NativeD" => cutData l.group κ hi hs hd hf β
local notation "NativeV" => componentEquiv l.group κ hi hs hd hf β

open WP.Topology.StandardOrientable

variable (c : Fin D.components) (z : ℍ)

local notation "Ω" => pieceGroup l.group K z
local notation "PlacedSide" => {s : Fin r × Fin 2 // D.edgeVertex s = c}
local notation "PlacedCusp" => {i : Fin n // D.cuspVertex i = c}
local notation "PlacedBoundary" => ConnectedComponents (boundary Ω (pieceDomain l.group K z))
local notation "R" => (W₀.typeData (D.genus c) (D.boundaryCount c) (st c)).reference

/-- The exact native geometric data of this chosen placed original piece. -/
structure PrescribedPlacedNativeReadout (hzK : z ∈ cutOpen l.group K) where
  sideLift : PlacedSide → BoundaryCutLift l.group K z
  sideBoundary : PlacedSide ≃ PlacedBoundary
  sideBoundary_spec : ∀ s, sideBoundary s = boundaryCutLiftComponent l.group K z (sideLift s)
  sideAxis_spec : ∀ s,
    axisLift l.group (sideLift s).val.1.val (sideLift s).val.2 = F.placedAxis q s.val
  sideClass_spec : ∀ s, (sideLift s).val.1.val = κ s.val.1
  cusp : PlacedCusp ≃ ParabolicCuspClass Ω
  cusp_spec : ∀ j, finiteCutCuspClassMap l.group K z hzK (cusp j) = β j.val
  standardPair : PairModel (finiteCutCompactCore l.group K z hzK)
    (markedCoreBoundary l.group K (orderedCut_simple l.group κ hs)
      (orderedCut_disjoint l.group κ hd) z hzK hf) (D.genus c) (D.boundaryCount c)
  deck : Deck (R).val ≃* Ω
  plane : ℍ ≃ₜ ℍ
  plane_positive : IsotopicToIdentity plane
  plane_equivariance : ∀ (a : Deck (R).val) y, plane ((a : PSL2) • y) = deck a • plane y
  deck_project : ∀ a : Deck (R).val, (QuotientGroup.mk (deck a : SL(2, ℝ)) : PSL2) =
    q c * (ρ c).val.hom a * (q c)⁻¹

include hDeck hAxis hCh hGroup in
/-- The actual developed native placement supplies all the readouts on
its own closed core, with the original vertex reference words. -/
theorem exists_prescribed_placed_native_readout
    (E : D.Isomorphism NativeD) (hz : z ∈ componentRegion Γ cut (C c))
    (hzK : z ∈ cutOpen l.group K)
    (hE : E.vertexEquiv c = NativeV (factoryVertex l.group K z hzK)) :
    Nonempty (PrescribedPlacedNativeReadout F q Γ l cut hs hd hf β c z hzK) := by
  obtain ⟨ι,hInj,hAxis',hClass⟩ := F.original_prescribed_native_side_lifts_with_classes
    q Γ l cut hDeck hAxis C hCh hGroup hi hs hd c z hz
  let v := NativeV (factoryVertex l.group K z hzK)
  let a : {i : Fin r × Fin 2 // (NativeD).edgeVertex i = E.vertexEquiv c} ≃
      {i : Fin r × Fin 2 // (NativeD).edgeVertex i = v} :=
    Equiv.subtypeEquivRight (fun i => by rw [hE])
  let b := native_arbitrary_lift_half_side_fibre_equiv l.group κ hi hs hd hf β z hzK
  let g : PlacedSide ≃ PlacedBoundary := (descriptorHalfSideFiberEquiv E c).trans (a.trans b.symm)
  let : Finite (PlacedBoundary) := finite_cut_boundary_components l.group K
    (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd) z hzK
  have hSurj : Surjective (fun s => boundaryCutLiftComponent l.group K z (ι s)) :=
    (Finite.injective_iff_surjective_of_equiv g).mp hInj
  let B := Equiv.ofBijective (fun s => boundaryCutLiftComponent l.group K z (ι s)) ⟨hInj,hSurj⟩
  let a' : {i : Fin n // (NativeD).cuspVertex i = E.vertexEquiv c} ≃
      {i : Fin n // (NativeD).cuspVertex i = v} :=
    Equiv.subtypeEquivRight (fun i => by rw [hE])
  let b' := native_arbitrary_lift_cusp_fibre_equiv l.group κ hi hs hd hf β z hzK
  let T : PlacedCusp ≃ ParabolicCuspClass Ω :=
    (descriptorCuspFiberEquiv E c).trans (a'.trans b'.symm)
  have hCusp (i : PlacedCusp) : finiteCutCuspClassMap l.group K z hzK (T i) = β i.val := by
    rw [native_arbitrary_lift_cusp_fibre_label l.group κ hi hs hd hf β z hzK]
    change β (b' (b'.symm (a' (descriptorCuspFiberEquiv E c i)))).val = β i.val
    rw [b'.apply_symm_apply]
    rfl
  obtain ⟨⟨Q⟩,_⟩ := native_arbitrary_lift_standard_pair l.group κ hi hs hd hf β z hzK
  have hGenus : (NativeD).genus (NativeV (factoryVertex l.group K z hzK)) = D.genus c := by
    rw [← hE,E.genus_eq]
  have hEnds :
      (NativeD).boundaryCount (NativeV (factoryVertex l.group K z hzK)) = D.boundaryCount c := by
    rw [← hE,descriptor_boundaryCount_eq E c]
  have hV : Deck (cutSurface Γ l K z) = (F.nativeAlgebra q).group c :=
    (prescribedNativeTuple_cutSurface_group Γ l cut (C c) hz).trans (hGroup c)
  obtain ⟨e,H,hH,hEquiv,hProj⟩ := F.exists_prescribed_native_piece_marking q Γ l cut c z hV
  refine ⟨⟨ι,B,fun _ => rfl,hAxis',hClass,T,hCusp,?_,e,H,hH,hEquiv,hProj⟩⟩
  simpa only [hGenus,hEnds] using Q

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
