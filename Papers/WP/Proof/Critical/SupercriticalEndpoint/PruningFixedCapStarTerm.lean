import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapSelectedStar
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapOriginalObservable
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapNativeChildGeometry

/-! The selected original pruning-cap summand is bounded by the very
term of the original WP sum with its physical waist and labelled star. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 13000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry WP.RandomGeometry.PlanarCut
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.CoreSL WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut WP.V5.Local.CutSlot
open WP.V5.ActualCutFibres WP.V5.Stage1.PositivePlanar
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.PruningCapScoreComparison WP.V5.Stage1.LogCuspBudget
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.Geometry.HyperbolicCusps

universe u v w z

local notation "CoreGroup" => {Γ : SurfaceGroup // (interior (CoreCover.coreDomain Γ.val.group)).Nonempty}

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)
  {SB : SourceBundle A AC.complete_domain} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G} (N : ClassicalBorderedWPSource W M)

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "D" => T.cut o
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)
local instance starTermDiscrete : DiscreteTopology (l).group := chosenSourceLift_discrete (B).surface
local instance starTermFree : IsCancelSMul (l).group ℍ := chosenSourceLift_free (B).surface
local notation "K" => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X κ)
local notation "cap" => Fin.succ (0 : Fin 1)

theorem original_trimmed_attachment_le_labelled_wp_star_term
    (hg : 2 ≤ g)
    (p : Fin (D).components → ℍ) (hp : ∀ c, p c ∈ cutOpen (l).group K)
    (hY : ∀ c, sourceImage B hc l K (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (U : Fin r → Finset (Fin (D).components))
    (hSide : ∀ i, (D).IsSide i (U i)) (hGenus : ∀ i, (D).SideGenus (U i) 0)
    (root : Fin (D).components) (hRoot : ∀ i, root ∉ U i) (i : Fin r)
    (d b : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hπ : b ≤ Real.pi / 6) (hdb : d ≤ b / 4) (hlen : ∀ j, H.length (κ j) ≤ d)
    (β : ∀ Y : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)
    (σ : Window B 1 d) (v : Fin (descriptor B hc l (β X) σ).components)
    (hWaist : σ.val 0 = A.primitiveEquiv g n X (κ i))
    (hImage : (piece B hc l (β X) σ v).point '' intrinsicInterior (piece B hc l (β X) σ v).model =
      pruningBlock (Cuts.cut o X κ ho) (U i) \ pruningTrace A κ i)
    (q : PlanarLabelBlocks n 1 (fun _ => ((D).cuspSet (U i)).card))
    (hk : 2 ≤ ((D).cuspSet (U i)).card) :
    let k := ((D).cuspSet (U i)).card
    let E := generalPlanarStarCut g n 1 (fun _ => k) q
    let st := generalPlanarStarCut_stable g n 1 (fun _ => k) q hg (fun _ => hk)
    let J := descriptor B hc l (β X) σ
    let mass (j : Fin r) := nativeSideMass A T AC o X κ l p (U j) (actualTrimmedAmbient (l).group K b)
    ∀ (a : MulticurveCutData.Isomorphism J E)
      (_ : ∀ e : MulticurveCutData.Isomorphism J E, e.vertexEquiv v = cap)
      (hs : Stable 0 (cuspCount E cap + 1))
      (F : ∀ y : ActualPoint A AC.complete_domain β E d,
        PieceTuple (G := G) E (actualLengths A AC.complete_domain β E d y).val),
    PointwiseReindexedFamily A AC.complete_domain β E d W N.slices st F →
    ∀ (f : CoreGroup → ℝ≥0∞)
      (hfConj : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group →
        f Γ = f Δ),
    (∀ (L : ℝ) (hL : 0 < L)
      (ρ : MarkedRepresentation (W.typeData 0 (cuspCount E cap + 1) hs).referencePeripheral
        (carrierBoundaryLengths (cuspCount E cap) (fun _ : Fin 1 => L))),
      f (representedCoreGroup _ _ ρ) =
        nativeFixedCapAttachmentMajorant M (cuspCount E cap) hs L hL d
          (nativeSourcePoint N.slices 0 (cuspCount E cap) 1 hs (fun _ => L) (fun _ => hL) ρ)) →
    (∑ j ∈ (D).internalEdges (U i), ENNReal.ofReal ((mass j / mass i)^2 *
      (conductance (H.length (κ j)) (physicalTrimmingRadius (H.length (κ j)) b))⁻¹)) ≤
      cutIntrinsicNumericTest W N.slices E st f hfConj cap
        (decode A AC.complete_domain β E d W N.slices st F ⟨X,σ,⟨a⟩⟩) := by
  intro k E st J mass a hCap hs F hF f hfConj hRead
  let x : ActualPoint A AC.complete_domain β E d := ⟨X,σ,⟨a⟩⟩
  obtain ⟨e,he⟩ := hF x
  have hv : e.vertexEquiv v = cap := hCap e
  obtain ⟨z,hz,hS,hD,hQ,hReg⟩ :=
    original_marked_one_waist_child_native_geometry A AC.complete_domain X (β X) σ v (κ i) hWaist
  have hPlanar : E.genus cap = 0 := by simp only [E,generalPlanarStarCut,Fin.succ_ne_zero,ite_false]
  let lab : Fin 1 ≃ CarrierSide E cap :=
    (Equiv.ofUnique (Fin 1) Unit).trans (generalPlanarStarLeafEdgeEquiv g n 1 (fun _ => k) q 0)
  have hK : cuspCount E cap = k := by
    rw [cuspCount_eq]
    exact (Fintype.card_congr (generalPlanarStarLeafCuspEquiv g n 1 (fun _ => k) q 0).symm).trans
      (Fintype.card_fin k)
  have hL : (actualLengths A AC.complete_domain β E d x).val 0 = H.length (κ i) := by
    change (B).curves.length (σ.val 0) = H.length (κ i)
    exact (congrArg (B).curves.length hWaist).trans (A.length_eq g n X (κ i))
  exact original_trimmed_attachment_le_original_cut_weight A T AC Cuts o X κ ho l N
    (by omega) p hp hY U hSide hGenus root hRoot i z hz hS hD (hReg.trans hImage)
    d b hb hsmall hπ hdb hlen β E st cap hPlanar lab hs F x e v hv (he v) hQ hK hL f hfConj hRead

end WP.V5.Stage1.PruningAttachment
