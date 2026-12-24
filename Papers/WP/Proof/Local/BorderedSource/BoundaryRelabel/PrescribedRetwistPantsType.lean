import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeRootedChamberType
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawGenus
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawCuspIncidence

/-! The literal native chamber has the exact genus and total end count
of its prescribed original piece, on the fixed cofinite placement. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Local.CutTree GraphSeam
open WP.V5.Local.CutNielsen WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open FiniteCut.GlobalFactory FiniteCut.OriginalBD

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (cut : Fin r → PSLAxis Γ)
  (hDeck : Deck Γ = GraphSeam.generated (F.nativeAlgebra q))
  (hPaths : ∀ a b, ∃ w : Word (F.nativeAlgebra q) a b, w.eval = 1)
  (hSimple : IsSimpleCut Γ cut)
  (hAxis : ∀ e, range (cut e).axis = F.placedAxis q (e,1))
  (hAxes : downstairsCut Γ cut = F.projectedSideAxes q Γ)
  (root : Fin D.components)
  (C : Fin D.components → Vertex Γ cut)
  (hCh : ∀ i, componentRegion Γ cut (C i) = placedInterior (ρ := ρ) q i)
  (P : PeripheralSystem Γ n)
  (hP : ∀ j, (P.generator j : PSL2) = placedCuspDeck (ρ := ρ) q j)

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "K" => orderedCut l.group κ

include hDeck hPaths hSimple hAxis hAxes root hCh hP in
/-- Both counts are read at the given literal lift of the actual
prescribed chamber and retain the original ordered labels. -/
theorem original_prescribed_rooted_chamber_type
    (hi : Function.Injective κ)
    (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
      (Ico 0 (Classes.length l.group (κ e))))
    (hd : ∀ e f, e ≠ f → Disjoint (Classes.trace l.group (κ e)) (Classes.trace l.group (κ f)))
    (hf : OrbitSurface.area l.group univ ≠ ⊤)
    (c : Fin D.components) (z : ℍ) (hz : z ∈ componentRegion Γ cut (C c)) :
    let hzK : z ∈ FiniteCut.cutOpen l.group K := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
    let B := borderedGeometry l.group K z hzK hf (orderedCut_simple l.group κ hs)
      (orderedCut_disjoint l.group κ hd)
    B.genus = D.genus c ∧ B.cusps + B.boundaries = D.boundaryCount c := by
  let β := peripheralCuspClassEquiv Γ l P
  let A := componentEquiv l.group κ hi hs hd hf β
  let E := cutData l.group κ hi hs hd hf β
  let C₀ := F.prescribedRawCutVertexEquiv_of_original_children Γ l cut q hSimple hDeck hPaths hAxes root
    C hCh hi hs hd hf β
  obtain ⟨flip,hEdge⟩ := F.prescribedRawCut_edge_eq_of_original_children Γ l cut q hSimple hDeck hPaths
    hAxis hAxes root C hCh hi hs hd hf β
  have hCusp := F.prescribedRawCut_cusp_eq_of_original_children q Γ l cut hSimple hDeck hPaths hAxes
    root C hCh hi hs hd hf P hP β (fun _ => rfl)
  have hGenus := F.prescribedRawCut_genus_eq_of_incidence_of_original_children Γ l cut q
    hSimple hDeck hPaths hAxes root C hCh hi hs hd hf β flip hCusp hEdge
  let hzK : z ∈ FiniteCut.cutOpen l.group K := (prescribedNativeTuple_cutOpen Γ l cut).symm ▸ hz.1
  let v := factoryVertex l.group K z hzK
  have hV : C₀ c = A v :=
    F.prescribedRawCutVertexEquiv_factoryVertex_of_original_children Γ l cut q hSimple hDeck hPaths hAxes
      root C hCh hi hs hd hf β c hz hzK
  have hInv : A.symm (C₀ c) = v := by rw [hV,A.symm_apply_apply]
  let B' := bordered l.group K hf (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd) v
  have hG : B'.genus = D.genus c := by
    have h := hGenus c
    change (bordered l.group K hf (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd)
      (A.symm (C₀ c))).genus = D.genus c at h
    rwa [hInv] at h
  have hB : B'.cusps + B'.boundaries = D.boundaryCount c := by
    have h := boundaryCount_eq_model l.group κ hi hs hd hf β (C₀ c)
    change E.boundaryCount (C₀ c) =
      (bordered l.group K hf (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd)
        (A.symm (C₀ c))).cusps +
      (bordered l.group K hf (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd)
        (A.symm (C₀ c))).boundaries at h
    rw [hInv] at h
    exact h.symm.trans (boundaryCount_eq_of_original_incidence D E C₀ flip hCusp hEdge c).symm
  obtain ⟨h₀,h₁,h₂⟩ := rooted_chamber_type_eq_factory l.group K z hzK hf
    (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd)
  exact ⟨h₀.trans hG,(congrArg₂ Nat.add h₁ h₂).trans hB⟩

#print axioms original_prescribed_rooted_chamber_type

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
