import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCutChambers
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawGenus
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawCuspIncidence
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedNativeChambers

/-! Read the actual native descriptor on the given developed family
without changing the continuously chosen placement or any raw word. -/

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
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open FiniteCut.MarkedCut FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ActualCuspCountProof

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {A : HyperbolicCurveGeometry.{u, v, w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (cut : Fin r → PSLAxis Γ) (C : Fin D.components → Vertex Γ cut)
  (hDeck : Deck Γ = generated (F.nativeAlgebra q)) (hSimple : IsSimpleCut Γ cut)
  (hPaths : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
  (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e, 1))
  (hOther : ∀ e, projection Γ '' F.placedAxis q (e, 0) = pslAxisTrace Γ (cut e))
  (hCh : ∀ c, componentRegion Γ cut (C c) = placedInterior (ρ := ρ) q c)
  (root : Fin D.components) (P : PeripheralSystem Γ n)
  (hP : ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) q j)

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "K" => orderedCut l.group κ
local notation "β" => peripheralCuspClassEquiv Γ l P

include hDeck hSimple hPaths hAxis hOther hCh root hP in
/-- The exact native cut of the already placed continuous graph is
isomorphic to its original descriptor, including the original cusp
labels and the actual vertices chosen by the placement. -/
theorem exists_prescribed_native_marked_descriptor
    (hi : Injective κ)
    (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
      (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ e f, e ≠ f → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ f)))
    (hf : OrbitSurface.area l.group univ ≠ ⊤) :
    ∃ E : D.Isomorphism (cutData l.group κ hi hs hd hf β),
      ∀ (c : Fin D.components) (z : ℍ) (_hz : z ∈ componentRegion Γ cut (C c))
        (hzK : z ∈ cutOpen l.group K),
        E.vertexEquiv c =
          componentEquiv l.group κ hi hs hd hf β (factoryVertex l.group K z hzK) := by
  have hAxes := F.downstairsCut_eq_projectedSideAxes q Γ cut hAxis hOther
  let V := F.prescribedRawCutVertexEquiv_of_original_children Γ l cut q hSimple hDeck hPaths
    hAxes root C hCh hi hs hd hf β
  obtain ⟨flip,hEdge⟩ := F.prescribedRawCut_edge_eq_of_original_children Γ l cut q hSimple hDeck
    hPaths hAxis hAxes root C hCh hi hs hd hf β
  have hCusp (j : Fin n) : V (D.cuspVertex j) = (cutData l.group κ hi hs hd hf β).cuspVertex j :=
    F.prescribedRawCut_cusp_eq_of_original_children q Γ l cut hSimple hDeck hPaths hAxes
      root C hCh hi hs hd hf P hP β (fun _ => rfl) j
  have hGenus := F.prescribedRawCut_genus_eq_of_incidence_of_original_children Γ l cut q
    hSimple hDeck hPaths hAxes root C hCh hi hs hd hf β flip hCusp hEdge
  let E : D.Isomorphism (cutData l.group κ hi hs hd hf β) := ⟨V,flip,hGenus,hCusp,hEdge⟩
  refine ⟨E,fun c z hz hzK => ?_⟩
  exact F.prescribedRawCutVertexEquiv_factoryVertex_of_original_children Γ l cut q hSimple
    hDeck hPaths hAxes root C hCh hi hs hd hf β c hz hzK

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
