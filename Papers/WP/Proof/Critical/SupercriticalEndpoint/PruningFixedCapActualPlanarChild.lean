import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapActualChild
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapChildSignature

/-! The exact marked planar original child selected by the pruning graph. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4500000

open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.RandomGeometry WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.EndpointCuts
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps WP.V5.GenuineChildCut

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
local instance planarPruningChildDiscrete : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance planarPruningChildFree : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface
local notation "F" => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X κ)

/-- The original WP child selected by the pruning side has its
physical open region, the actual inherited waist length and the correct
original planar and cusp signature, in the same marked child. -/
theorem exists_actual_planar_one_waist_pruning_cap_marked_child
    (hStable : Stable g n) (hg : 1 ≤ g) (δ : ℝ)
    (hAgree : PhysicalShortWaistTypeAgreement A T AC X (β X) δ)
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen (l).group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (i : Fin r) (hδ : H.length (κ i) ≤ δ)
    (U : Finset (Fin (T.cut o).components)) (hU : (T.cut o).IsSide i U)
    (hGenus : (T.cut o).SideGenus U 0)
    (hSmall : 2 * ((T.cut o).cuspSet U).card < 2*g+n) :
    ∃ (σ : Window B 1 δ) (v : Fin (descriptor B hc l (β X) σ).components),
      (piece B hc l (β X) σ v).point '' intrinsicInterior (piece B hc l (β X) σ v).model =
        pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i ∧
      let D := descriptor B hc l (β X) σ
      let d := nativeTuple B hc l σ
      let st := cut_stable B hc l d (nativeTuple_injective B hc l σ)
        (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ) (β X)
      let a : MulticurveCutData.Isomorphism D D :=
        ⟨Equiv.refl _,fun _ => false,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
      let q : ActualPoint A AC.complete_domain β D δ := ⟨X,σ,⟨a⟩⟩
      (actualLengths A AC.complete_domain β D δ q).val 0 = H.length (κ i) ∧
      D.genus v = 0 ∧ CutGraphData.cuspCount D v = ((T.cut o).cuspSet U).card ∧
      CutGraphData.degree D v = 1 ∧
      ∃ Y, ReindexedPieceIdentification A AC.complete_domain β D δ W Slices st q a v Y := by
  obtain ⟨σ,v,hWaist,hImage,hMark⟩ :=
    exists_actual_one_waist_pruning_cap_marked_child A T AC Cuts o X κ ho β W Slices
      hStable i δ hδ U hU
  obtain ⟨hPlanar,hCusp,hCuff⟩ :=
    original_pruning_cap_marked_child_signature A T AC Cuts o X κ ho
      hg (β X) δ hAgree p hp hY i hδ U hU hGenus hSmall σ v hWaist hImage
  refine ⟨σ,v,hImage,?_,hPlanar,hCusp,hCuff,hMark⟩
  change (B).curves.length (σ.val 0) = H.length (κ i)
  exact (congrArg (B).curves.length hWaist).trans (A.length_eq g n X (κ i))

end WP.V5.Stage1.PruningAttachment
