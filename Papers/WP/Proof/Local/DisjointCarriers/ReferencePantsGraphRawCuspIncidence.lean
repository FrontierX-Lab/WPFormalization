import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphRawIncidence
import Papers.WP.Proof.Local.CoreEndsDictionary.CuspClasses
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawCuspIncidence

/-! The inherited marked cusp labels enter the actual cut-data incidence on
the same original chamber as its geodesic sides. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CutTree
open WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.CoreEndsDictionary GraphSeam
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {peripheral : ∀ c, FN.PeripheralSystem (R c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (peripheral c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ}
  (F : ReferencePantsGraphFrames D x peripheral ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (cut : Fin r → PSLAxis Γ)

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "K" => orderedCut l.group (prescribedNativeTuple Γ l cut)

/-- The inherited cusp is assigned by the actual primitive parabolic of
the original child, with the specified label and unchanged ambient deck
map. The vertex index is the same one used by `prescribedRawCut_edge_eq`. -/
theorem prescribedRawCut_cusp_eq_of_child_atlas
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ChildCuffAtlas ρ) (root : Fin D.components)
    (C : Fin D.components → Vertex Γ cut)
    (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
    (hi : Function.Injective κ)
    (hs : ∀ e, Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group ∘
      (Classes.representative l.group (κ e)).axis) (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
    (P : PeripheralSystem Γ n)
    (hP : ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) q j)
    (β : Fin n ≃ ParabolicCuspClass l.group)
    (hβ : ∀ j, β j = peripheralCuspClass Γ l P j) (j : Fin n) :
    F.prescribedRawCutVertexEquiv_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes hAtlas root
      C hCh hi hs hd hf β (D.cuspVertex j) = (cutData l.group κ hi hs hd hf β).cuspVertex j := by
  let i := D.cuspVertex j
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ cut (C i)
  have hzRaw : z ∈ FiniteCut.cutOpen l.group K := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
  let a := peripheralPrimitive Γ l P j
  have haPSL : l.equivalence a.val = P.generator j := l.equivalence.apply_symm_apply _
  have haMem : (P.generator j : PSL2) ∈ (F.nativeAlgebra q).group i := hP j ▸ F.placedCuspDeck_mem q j
  have hzI : z ∈ (F.nativeGeometry q).interior i := by
    change z ∈ placedInterior (ρ := ρ) q i
    rw [← hCh i]
    exact hz
  have haz : a.val • z ∈ FiniteCut.cutComponent l.group K z := by
    rw [prescribedNativeTuple_chamber_eq Γ l cut (C i) hz,hCh i]
    change (a.val : SL(2,ℝ)) • z ∈ (F.nativeGeometry q).interior i
    rw [← lift_action (Deck Γ) l a.val z,haPSL]
    exact (F.nativeGeometry q).preserves i ⟨P.generator j,haMem⟩ z hzI
  have ha : (a.val : SL(2,ℝ)) ∈ pieceGroup l.group K z :=
    Subgroup.mem_map.mpr ⟨a.val,mem_pieceStabilizer_of_point l.group K z a.val z
      (mem_cutComponent l.group K z hzRaw) haz,rfl⟩
  have hv : GlobalFactory.cuspVertex l.group K (β j) = factoryVertex l.group K z hzRaw := by
    rw [hβ j]
    exact original_cuspVertex_of_mem_pieceGroup l.group K z hzRaw a ha
  rw [F.prescribedRawCutVertexEquiv_factoryVertex_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes hAtlas root
    C hCh hi hs hd hf β i hz hzRaw,← hv]
  rfl

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
