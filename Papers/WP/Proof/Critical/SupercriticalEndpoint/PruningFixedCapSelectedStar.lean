import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapActualChild
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapChildSignature
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapStarIndex

/-! The selected physical pruning cap belongs to its original labelled
one-waist star. Every allowable descriptor isomorphism selects that child. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000

open Set
open scoped UpperHalfPlane MatrixGroups Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.EndpointCuts WP.V5.PreassignedCut
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel FiniteCut GlobalFactory

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)
  (β : ∀ Y : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)
  {SB : SourceBundle A AC.complete_domain} (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local instance starSelectedDiscrete : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance starSelectedFree : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface
local notation "F" => WP.V5.Local.CoreSL.cutClasses (BorderedGeometry.surface B) hc
  (BorderedGeometry.curves B) l (physicalCut A X κ)

include W Slices in
theorem exists_original_pruning_cap_labelled_star
    (hStable : Stable g n) (hg : 1 ≤ g) (d : ℝ)
    (hAgree : PhysicalShortWaistTypeAgreement A T AC X (β X) d)
    (p : Fin (T.cut o).components → ℍ)
    (hp : ∀ c, p c ∈ cutOpen (l).group F)
    (hY : ∀ c, WP.V5.PreassignedCut.sourceImage B hc l F (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (i : Fin r) (hd : H.length (κ i) ≤ d)
    (U : Finset (Fin (T.cut o).components)) (hU : (T.cut o).IsSide i U)
    (hGenus : (T.cut o).SideGenus U 0)
    (hSmall : 2 * ((T.cut o).cuspSet U).card < 2*g+n) :
    ∃ (σ : Window B 1 d) (v : Fin (descriptor B hc l (β X) σ).components),
      σ.val 0 = A.primitiveEquiv g n X (κ i) ∧
      (piece B hc l (β X) σ v).point '' intrinsicInterior (piece B hc l (β X) σ v).model =
        pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i ∧
      let D := descriptor B hc l (β X) σ
      let k := ((T.cut o).cuspSet U).card
      ∃ (q : PlanarLabelBlocks n 1 (fun _ => k))
        (_ : MulticurveCutData.Isomorphism D (generalPlanarStarCut g n 1 (fun _ => k) q)),
        ∀ a : MulticurveCutData.Isomorphism D (generalPlanarStarCut g n 1 (fun _ => k) q),
          a.vertexEquiv v = Fin.succ (0 : Fin 1) := by
  obtain ⟨σ,v,hWaist,hImage,_⟩ :=
    exists_actual_one_waist_pruning_cap_marked_child A T AC Cuts o X κ ho β W Slices
      hStable i d hd U hU
  obtain ⟨hPlanar,hCusp,hCuff⟩ := original_pruning_cap_marked_child_signature A T AC Cuts o X κ ho
    hg (β X) d hAgree p hp hY i hd U hU hGenus hSmall σ v hWaist hImage
  let D := descriptor B hc l (β X) σ
  have hEuler := cut_euler B hc l (nativeTuple B hc l σ)
    (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ)
    (β X) (A.topology g n X).2 (A.cusped g n X)
  rw [(A.topology g n X).1] at hEuler
  have h := degree_one_planar_child_has_actual_one_waist_star D hg
    (descriptor_connected B hc l (β X) σ) hEuler v hPlanar hCuff
  refine ⟨σ,v,hWaist,hImage,?_⟩
  have hK : CutGraphData.cuspCount D v = ((T.cut o).cuspSet U).card := hCusp
  dsimp only at h
  rw [hK] at h
  exact h

end WP.V5.Stage1.PruningAttachment
