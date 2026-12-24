import Papers.WP.Proof.Local.DisjointCarriers.ReferenceNativePieceArea
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphRawIncidence
import Papers.WP.Proof.Topology.ActualMarkedCutFiberStability
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawGenus
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFrickeArea
import Papers.WP.Proof.Topology.ActualFiniteCutCanonicalRegion

/-! Compare the original genus of a raw cut component with the genus
of its prescribed piece, for the exact vertex and incidence maps. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP WP.V5.Local.CutTree
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.GenuineChildCut GraphSeam
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut.RegionCompletion

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {peripheral : ∀ c, FN.PeripheralSystem (R c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (peripheral c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ}

namespace ReferencePantsGraphFrames

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (cut : Fin r → PSLAxis Γ)
  (F : ReferencePantsGraphFrames D x peripheral ρ τ) (q : Fin D.components → PSL2)

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "K" => orderedCut l.group κ

/-- The genus field of the original raw cut descriptor. The two incidence
equalities use the same vertex map and the exact cusp and signed seam
labels, so the Gauss–Bonnet comparison uses the correct boundary count. -/
theorem prescribedRawCut_genus_eq_of_incidence_of_child_atlas
    (stock : ∀ c, FN.ReferencePants (R c) (peripheral c) (D.genus c))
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
    (β : Fin n ≃ ParabolicCuspClass l.group) (flip : Fin r → Bool) :
    let E := cutData l.group κ hi hs hd hf β
    let f := F.prescribedRawCutVertexEquiv_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes hAtlas root
      C hCh hi hs hd hf β
    (∀ j, f (D.cuspVertex j) = E.cuspVertex j) →
    (∀ e j, f (D.edgeVertex (e,j)) = E.edgeVertex (e,if flip e then j.rev else j)) →
    ∀ i, E.genus (f i) = D.genus i := by
  let E := cutData l.group κ hi hs hd hf β
  let f := F.prescribedRawCutVertexEquiv_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes hAtlas root
    C hCh hi hs hd hf β
  dsimp only
  intro hCusp hEdge i
  change E.genus (f i) = D.genus i
  obtain ⟨z,hz⟩ := componentRegion_nonempty Γ cut (C i)
  have hzRaw : z ∈ FiniteCut.cutOpen l.group K :=
    (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
  let v := factoryVertex l.group K z hzRaw
  let a := componentEquiv l.group κ hi hs hd hf β v
  have hv : f i = a :=
    F.prescribedRawCutVertexEquiv_factoryVertex_of_child_atlas Γ l cut q hSimple hDeck hConnect hAxes hAtlas root
      C hCh hi hs hd hf β i hz hzRaw
  let hS := orderedCut_simple l.group κ hs
  let hD := orderedCut_disjoint l.group κ hd
  let Q := bordered l.group K hf hS hD v
  have hGenus : E.genus a = Q.genus := by
    change (bordered l.group K hf hS hD
      ((componentIndex l.group K hf hS hD).symm ((componentIndex l.group K hf hS hD) v))).genus = _
    rw [Equiv.symm_apply_apply]
  have hCount : E.boundaryCount a = Q.cusps + Q.boundaries := by
    have h := boundaryCount_eq_model l.group κ hi hs hd hf β a
    change E.boundaryCount a = (bordered l.group K hf hS hD
      ((componentIndex l.group K hf hS hD).symm ((componentIndex l.group K hf hS hD) v))).cusps +
      (bordered l.group K hf hS hD
      ((componentIndex l.group K hf hS hD).symm ((componentIndex l.group K hf hS hD) v))).boundaries at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  have hDCount : D.boundaryCount i = Q.cusps + Q.boundaries := by
    rw [← hCount,← hv]
    exact boundaryCount_eq_of_original_incidence D E f flip hCusp hEdge i
  obtain ⟨hChildArea,⟨lc⟩⟩ :=
    F.original_prescribed_raw_piece_area_and_lift q Γ l cut hDeck hConnect i (C i) (hCh i) hz
  let z' := GlobalFactory.lift l.group K v
  have hz' : z' ∈ FiniteCut.cutOpen l.group K := lift_mem l.group K v
  have hImage : ambientComponentImage l.group K z = ambientComponentImage l.group K z' :=
    factory_image_eq l.group K z hzRaw
  have hArea : Q.surface.area univ = convexCoreArea (markedImage (ρ i)) := by
    calc
      _ = WP.Geometry.HyperbolicModel.OrbitSurface.area l.group (ambientComponentImage l.group K z') :=
        (canonical_area_interior l.group K z' hz').symm
      _ = WP.Geometry.HyperbolicModel.OrbitSurface.area l.group (ambientComponentImage l.group K z) :=
        congrArg (WP.Geometry.HyperbolicModel.OrbitSurface.area l.group) hImage.symm
      _ = _ := (canonical_area_interior l.group K z hzRaw).trans hChildArea
  have hAreaReal := congrArg ENNReal.toReal hArea
  rw [Q.gauss_bonnet,WP.V5.Local.MarkedReference.actual_reference_pants_marked_convex_core_area
    (stock i) (stock i).stable (D.boundaryLengths x.val i) (ρ i) lc] at hAreaReal
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi * (Q.negativeEuler:ℝ))] at hAreaReal
  have hEuler := mul_left_cancel₀ (by positivity : (2*Real.pi:ℝ) ≠ 0) hAreaReal
  have hQEuler : (Q.negativeEuler:ℝ)+2 = 2*(Q.genus:ℝ)+(Q.cusps:ℝ)+(Q.boundaries:ℝ) := by
    exact_mod_cast Q.euler_eq
  have hCountReal : (D.boundaryCount i:ℝ) = (Q.cusps:ℝ)+(Q.boundaries:ℝ) := by
    exact_mod_cast hDCount
  have hReal : (Q.genus:ℝ) = (D.genus i:ℝ) := by linarith
  rw [hv,hGenus]
  exact_mod_cast hReal

end ReferencePantsGraphFrames
end WP.V5.Stage1.DisjointCarriers
