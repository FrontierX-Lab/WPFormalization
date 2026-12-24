import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAmbientMask
import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistRecording
import Papers.WP.Proof.Local.GenuineCutFamily.Family

/-! The selected pruning cap is the actual marked child of its physical
one-waist cut, with the exact original labelled child moduli point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

open Set
open scoped UpperHalfPlane MatrixGroups Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.RandomGeometry WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.FixedEnergy WP.V5.EndpointCuts
open WP.Geometry.HyperbolicCusps
open WP.V5.GenuineChildCut WP.V5.ReindexedCut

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

private theorem mark_self_descriptor_child
    (hStable : Stable g n) {δ : ℝ} (σ : Window B 1 δ)
    (v : Fin (descriptor B hc l (β X) σ).components) :
    let D := descriptor B hc l (β X) σ
    let d := nativeTuple B hc l σ
    let st := cut_stable B hc l d (nativeTuple_injective B hc l σ)
      (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ) (β X)
    let a : MulticurveCutData.Isomorphism D D :=
      ⟨Equiv.refl _,fun _ => false,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
    let p : ActualPoint A AC.complete_domain β D δ := ⟨X,σ,⟨a⟩⟩
    ∃ Y, ReindexedPieceIdentification A AC.complete_domain β D δ W Slices st p a v Y := by
  let D := descriptor B hc l (β X) σ
  let d := nativeTuple B hc l σ
  let st := cut_stable B hc l d (nativeTuple_injective B hc l σ)
    (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ) (β X)
  let a : MulticurveCutData.Isomorphism D D :=
    ⟨Equiv.refl _,fun _ => false,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  let p : ActualPoint A AC.complete_domain β D δ := ⟨X,σ,⟨a⟩⟩
  exact exists_actual_piece_identification A AC.complete_domain W Slices D δ β st hStable p a v

include Cuts ho in
/-- The actual cut integrand can read the selected cap through the stored
original pointwise marked-piece identification. Its collar waist and
interior both come from the specified original pruning side. -/
theorem exists_actual_one_waist_pruning_cap_marked_child
    (hStable : Stable g n) (i : Fin r) (δ : ℝ) (hδ : H.length (κ i) ≤ δ)
    (U : Finset (Fin (T.cut o).components)) (hU : (T.cut o).IsSide i U) :
    ∃ (σ : Window B 1 δ) (v : Fin (descriptor B hc l (β X) σ).components),
      σ.val 0 = A.primitiveEquiv g n X (κ i) ∧
      (piece B hc l (β X) σ v).point '' intrinsicInterior (piece B hc l (β X) σ v).model =
        pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i ∧
      let D := descriptor B hc l (β X) σ
      let d := nativeTuple B hc l σ
      let st := cut_stable B hc l d (nativeTuple_injective B hc l σ)
        (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ) (β X)
      let a : MulticurveCutData.Isomorphism D D :=
        ⟨Equiv.refl _,fun _ => false,fun _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
      let p : ActualPoint A AC.complete_domain β D δ := ⟨X,σ,⟨a⟩⟩
      ∃ Y, ReindexedPieceIdentification A AC.complete_domain β D δ W Slices st p a v Y := by
  let f : Fin 1 → H.Primitive g n X := fun _ => κ i
  obtain ⟨oi,hoi,_⟩ := T.orbit_partition X f (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => T.orbit_simple o X κ ho i) (fun a b hab => (hab (Subsingleton.elim a b)).elim)
  obtain ⟨c,hC,_⟩ := pruningBlock_side_eq_single_cut_piece (ho := ho) AC Cuts i hU oi hoi
  have hLen : (∑ e, H.length (f e)) ≤ δ := by
    simpa only [Fin.sum_univ_one] using hδ
  have hStar : ∀ e : Fin 1, ∃ b : Fin 2, (T.cut oi).edgeVertex (e,b) = c := by
    intro e
    obtain ⟨s,hs⟩ := WP.Critical.CutGraphData.edgeVertex_surjective (T.cut oi) (by decide : 1 ≤ 1) (T.cut_connected oi) c
    rcases s with ⟨j,b⟩
    exact ⟨b,Subsingleton.elim j e ▸ hs⟩
  obtain ⟨σ,v,hWaist,hImage,_,_⟩ :=
    actual_star_cut_native_match A T AC Cuts X (β X) f oi hoi hLen c hStar
  refine ⟨σ,v,hWaist 0,?_ ,?_⟩
  · exact hImage.symm.trans hC.symm
  · exact mark_self_descriptor_child A T AC X β W Slices hStable σ v

end WP.V5.Stage1.PruningAttachment
