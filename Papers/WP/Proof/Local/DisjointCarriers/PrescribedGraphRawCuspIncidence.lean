import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawIncidence
import Papers.WP.Proof.Local.CoreEndsDictionary.CuspClasses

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

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge GlobalFactory
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

/-- An actual primitive ambient cusp carried by an arbitrary upstairs
chamber has exactly that chamber's vertex in the original cut catalog. -/
theorem original_cuspVertex_of_mem_pieceGroup (K : Finset (Classes.Primitive Δ))
    (z : ℍ) (hz : z ∈ cutOpen Δ K) (a : primitiveParabolics Δ)
    (ha : (a.val : SL(2,ℝ)) ∈ pieceGroup Δ K z) :
    GlobalFactory.cuspVertex Δ K (Quotient.mk (parabolicCuspSetoid Δ) a) =
      factoryVertex Δ K z hz := by
  let v := factoryVertex Δ K z hz
  let w := GlobalFactory.lift Δ K v
  let d := factoryTransporter Δ K z hz
  have hU := factoryTransporter_spec Δ K z hz
  have hStab : a.val ∈ pieceStabilizer Δ K z := by
    obtain ⟨b,hb,hbval⟩ := Subgroup.mem_map.mp ha
    have hba : b = a.val := Subtype.ext hbval
    exact hba ▸ hb
  have hzGroup : a.val • z ∈ cutComponent Δ K z := by
    change (fun p : ℍ => a.val • p) '' cutComponent Δ K z = cutComponent Δ K z at hStab
    exact hStab.subset ⟨z,mem_cutComponent Δ K z hz,rfl⟩
  have hdz : d • z ∈ cutComponent Δ K w :=
    hU.subset ⟨z,mem_cutComponent Δ K z hz,rfl⟩
  let b := conjugateParabolic Δ a d
  have hbdz : b.val • (d • z) ∈ cutComponent Δ K w := by
    change (d * a.val * d⁻¹) • (d • z) ∈ cutComponent Δ K w
    simp only [mul_smul,inv_smul_smul]
    exact hU.subset ⟨a.val • z,hzGroup,rfl⟩
  have hb : (b.val : SL(2,ℝ)) ∈ groupAt Δ K v :=
    Subgroup.mem_map.mpr ⟨b.val,mem_pieceStabilizer_of_point Δ K w b.val (d • z) hdz hbdz,rfl⟩
  let c := restrictParabolic Δ K v b hb
  let C : ParabolicCuspClass (groupAt Δ K v) := Quotient.mk _ c
  have hClass : globalCuspMap Δ K ⟨v,C⟩ =
      (Quotient.mk (parabolicCuspSetoid Δ) a : ParabolicCuspClass Δ) := by
    change Quotient.mk (parabolicCuspSetoid Δ)
      (promotePieceParabolic Δ K w (lift_mem Δ K v) c) = _
    rw [promote_restrictParabolic,conjugateParabolic_class]
  rw [← hClass,globalCuspMap_vertex]

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CutTree
open WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.CoreEndsDictionary GraphSeam
open WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}
  (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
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

/-- The inherited cusp is assigned by the actual primitive parabolic of
the original child, with the specified label and unchanged ambient deck
map. The vertex index is the same one used by `prescribedRawCut_edge_eq`. -/
theorem prescribedRawCut_cusp_eq
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (hAtlas : ClassicalMarkedCuffBoundaryAtlas) (root : Fin D.components)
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
    F.prescribedRawCutVertexEquiv Γ l cut q hSimple hDeck hConnect hAxes hAtlas root
      C hCh hi hs hd hf β (D.cuspVertex j) = (cutData l.group κ hi hs hd hf β).cuspVertex j :=
  F.prescribedRawCut_cusp_eq_of_child_atlas q Γ l cut hSimple hDeck hConnect hAxes
    (fun i => hAtlas _ _ _ (ρ i)) root C hCh hi hs hd hf P hP β hβ j

theorem prescribedRawCut_cusp_eq_of_original_children
    (hSimple : IsSimpleCut Γ cut) (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
    (hConnect : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
    (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
    (root : Fin D.components)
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
    F.prescribedRawCutVertexEquiv_of_original_children Γ l cut q hSimple hDeck hConnect hAxes root
      C hCh hi hs hd hf β (D.cuspVertex j) = (cutData l.group κ hi hs hd hf β).cuspVertex j :=
  F.prescribedRawCut_cusp_eq_of_child_atlas q Γ l cut hSimple hDeck hConnect hAxes
    (original_childCuffAtlas (ρ := ρ)) root C hCh hi hs hd hf P hP β hβ j


end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
