import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapOriginalTopology
import Papers.WP.Proof.Local.ActualCutComponentFamily.Components

/-! Signature of the selected pruning cap on the literal marked child of
the same one-waist cut. -/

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
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Stage1.PruningCapScoreComparison WP.V5.EndpointCuts WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local instance childSignatureDiscrete : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance childSignatureFree : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface
local notation "F" => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l (physicalCut A X κ)
local notation "E" i => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l (physicalCut A X (fun _ : Fin 1 => κ i))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

theorem original_pruning_cap_marked_child_signature
    (hg : 1 ≤ g) (β : Fin n ≃ ParabolicCuspClass (l).group) (δ : ℝ)
    (hAgree : PhysicalShortWaistTypeAgreement A T AC X β δ)
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen (l).group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (i : Fin r) (hδ : H.length (κ i) ≤ δ)
    (U : Finset (Fin (T.cut o).components)) (hU : (T.cut o).IsSide i U) (hGen : (T.cut o).SideGenus U 0)
    (hSmall : 2 * ((T.cut o).cuspSet U).card < 2*g+n)
    (σ : Window B 1 δ) (v : Fin (descriptor B hc l β σ).components)
    (hWaist : σ.val 0 = A.primitiveEquiv g n X (κ i))
    (hImage : (piece B hc l β σ v).point '' intrinsicInterior (piece B hc l β σ v).model =
      pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i) :
    let D := descriptor B hc l β σ
    D.genus v = 0 ∧ CutGraphData.cuspCount D v = ((T.cut o).cuspSet U).card ∧
      CutGraphData.degree D v = 1 := by
  intro D
  let d := nativeTuple B hc l σ
  let di := nativeTuple_injective B hc l σ
  let ds := nativeTuple_simple B hc l σ
  let dd := nativeTuple_disjoint B hc l σ
  let F₁ := MarkedCut.orderedCut (l).group d
  let z := componentPoint B hc l d di ds dd β v
  have hz : z ∈ cutOpen (l).group F₁ := lift_mem (l).group _ _
  let hs := MarkedCut.orderedCut_simple (l).group d ds
  let hd := MarkedCut.orderedCut_disjoint (l).group d dd
  have hF : F₁ = E i := by
    have hAll (j : Fin 1) : σ.val j = A.primitiveEquiv g n X (κ i) :=
      Subsingleton.elim (0 : Fin 1) j ▸ hWaist
    ext c
    simp [F₁,d,MarkedCut.orderedCut,nativeTuple,physicalCut,cutClasses,hAll]
  have hRegion : sourceImage B hc l F₁ z =
      (piece B hc l β σ v).point '' intrinsicInterior (piece B hc l β σ v).model := by
    change (sourceIsometry (B).surface hc l) '' ambientComponentImage (l).group F₁ z =
      (pieceAt B hc l d di ds dd β v).point '' intrinsicInterior (pieceAt B hc l d di ds dd β v).model
    rw [pieceAt,IntrinsicULift.sourcePiece_image]
    exact congrArg ((sourceIsometry (B).surface hc l) '' ·)
      (IntrinsicBoundary.ambient_image_interior (l).group F₁ z hz hf hs hd).symm
  let signature (J : Finset (Classes.Primitive (l).group)) : Prop :=
    ∀ (hJz : z ∈ cutOpen (l).group J)
      (hJs : ∀ c ∈ J, InjOn (OrbitSurface.projection (l).group ∘ (Classes.representative (l).group c).axis)
        (Ico 0 (Classes.length (l).group c)))
      (hJd : ∀ c ∈ J, ∀ d ∈ J, c ≠ d → Disjoint (Classes.trace (l).group c) (Classes.trace (l).group d)),
      sourceImage B hc l J z = pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i →
      let Q := OriginalBD.borderedGeometry (l).group J z hJz hf hJs hJd
      Q.cusps = ((T.cut o).cuspSet U).card ∧ Q.boundaries = 1 ∧
        OriginalBD.geometricGenus (l).group J z hJz hf hJs hJd = 0
  have hE : signature (E i) := fun hz₁ hs₁ hd₁ hOpen =>
    original_pruning_cap_topology_of_small_waist_agreement A T AC Cuts o X κ ho
      hg β δ hAgree p hp hY i hδ U hU hGen hSmall z hz₁ hs₁ hd₁ hOpen
  have hMarked : signature F₁ := hF.symm ▸ hE
  obtain ⟨hCusp,hCuff,hPlanar⟩ := hMarked hz hs hd (hRegion.trans hImage)
  exact ⟨hPlanar,
    (pieceAt_cusps B hc l d di ds dd β v).symm.trans hCusp,
    (pieceAt_boundaries B hc l d di ds dd β v).symm.trans hCuff⟩

end WP.V5.Stage1.PruningAttachment
