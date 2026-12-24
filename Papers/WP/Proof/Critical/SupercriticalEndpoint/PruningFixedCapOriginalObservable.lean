import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapActualCutWeight
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapOriginalCuff

/-! The paper's trimmed Q.7 attachment sum is dominated by the
joint cut observable on the actual selected one-cuff child. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 12000000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.CoreSL WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.GenuineChildCut
open WP.V5.Local.CutSlot WP.V5.BoundaryRelabelProposal.Actual WP.V5.ActualCutFibres
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget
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
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "D" => T.cut o
local instance originalObservableDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance originalObservableFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "K" => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X κ)
local notation "E" i => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X (fun _ : Fin 1 => κ i))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

theorem original_trimmed_attachment_le_original_cut_weight
    {SB : SourceBundle A AC.complete_domain} {W : ClassicalWPSource SB}
    {M : HuangBorderedModuliFamily.{u,v,w} G} (N : ClassicalBorderedWPSource W M)
    (hg : 1 ≤ g) (p : Fin (D).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group K)
    (hY : ∀ c, sourceImage B hc l K (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (U : Fin r → Finset (Fin (D).components))
    (hSide : ∀ i, (D).IsSide i (U i)) (hGenus : ∀ i, (D).SideGenus (U i) 0)
    (root : Fin (D).components) (hRoot : ∀ i, root ∉ U i) (i : Fin r)
    (z : ℍ) (hz : z ∈ cutOpen l.group (E i))
    (hSimple : ∀ c ∈ E i,
      InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
        (Ico 0 (Classes.length l.group c)))
    (hDisjoint : ∀ c ∈ E i, ∀ d ∈ E i, c ≠ d →
      Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hOpen : sourceImage B hc l (E i) z = pruningBlock (Cuts.cut o X κ ho) (U i) \ pruningTrace A κ i)
    (d b : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hπ : b ≤ Real.pi / 6) (hdb : d ≤ b / 4) (hlen : ∀ j, H.length (κ j) ≤ d)
    (β : ∀ Y : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)
    (D₁ : MulticurveCutData n 1)
    (st : ∀ c, Stable (D₁.genus c) (D₁.boundaryCount c))
    (c : Fin D₁.components) (hCPlanar : D₁.genus c = 0) (lab : Fin 1 ≃ CarrierSide D₁ c)
    (hs : Stable 0 (cuspCount D₁ c + 1))
    (F : ∀ q : ActualPoint A AC.complete_domain β D₁ d,
      PieceTuple (G := G) D₁ (actualLengths A AC.complete_domain β D₁ d q).val)
    (q : ActualPoint A AC.complete_domain β D₁ d)
    (a : MulticurveCutData.Isomorphism (actualDescriptor A AC.complete_domain β D₁ d q) D₁)
    (v : Fin (actualDescriptor A AC.complete_domain β D₁ d q).components) (hv : a.vertexEquiv v = c)
    (hBranch : ReindexedPieceIdentification A AC.complete_domain β D₁ d W N.slices st q a v
      (F q (a.vertexEquiv v)))
    (hQ : (actualPiece A AC.complete_domain β D₁ d q v).model.surface =
      IntrinsicULift.liftSurface.{u} (finiteCutQuotientSurface l.group hf (E i) hSimple hDisjoint z hz))
    (hK : cuspCount D₁ c = ((D).cuspSet (U i)).card)
    (hL : (actualLengths A AC.complete_domain β D₁ d q).val 0 = H.length (κ i))
    (f : CoreGroup → ℝ≥0∞)
    (hfConj : ∀ Γ Δ q, Γ.val.val.group.map (MulAut.conj q).toMonoidHom = Δ.val.val.group → f Γ = f Δ)
    (hRead : ∀ (L : ℝ) (hL : 0 < L)
      (ρ : MarkedRepresentation (W.typeData 0 (cuspCount D₁ c + 1) hs).referencePeripheral
        (carrierBoundaryLengths (cuspCount D₁ c) (fun _ : Fin 1 => L))),
      f (representedCoreGroup _ _ ρ) =
        nativeFixedCapAttachmentMajorant M (cuspCount D₁ c) hs L hL d
          (nativeSourcePoint N.slices 0 (cuspCount D₁ c) 1 hs (fun _ => L) (fun _ => hL) ρ)) :
    let mass (j : Fin r) := nativeSideMass A T AC o X κ l p (U j) (actualTrimmedAmbient l.group K b)
    (∑ j ∈ (D).internalEdges (U i), ENNReal.ofReal ((mass j / mass i)^2 *
      (conductance (H.length (κ j)) (physicalTrimmingRadius (H.length (κ j)) b))⁻¹)) ≤
      cutIntrinsicNumericTest W N.slices D₁ st f hfConj c
        (decode A AC.complete_domain β D₁ d W N.slices st F q) := by
  intro mass
  let Q := finiteCutQuotientSurface l.group hf (E i) hSimple hDisjoint z hz
  let x := actualLengths A AC.complete_domain β D₁ d q
  obtain ⟨ρ,C,hValue⟩ :=
    original_attachment_weight_at_actual_cut_child N.slices D₁ st c hCPlanar lab hs β d F
      q a v hv hBranch Q hQ f hfConj hRead
  have hOne := original_native_separating_waist_has_one_cuff A T AC Cuts o X κ ho l
    hg i (U i) (hSide i) (hGenus i) z hz hSimple hDisjoint
  have hBound (k' : ℕ) (L' : ℝ) (hs' : Stable 0 (k'+1)) (hL' : 0 < L')
      (hk : k' = ((D).cuspSet (U i)).card) (hℓ : L' = H.length (κ i))
      (τ : MarkedRepresentation (W.typeData 0 (k'+1) hs').referencePeripheral
        (carrierBoundaryLengths k' (fun _ : Fin 1 => L')))
      (Cτ : CoreCoordinateRealization Q (markedImage τ)) :
      (∑ j ∈ (D).internalEdges (U i), ENNReal.ofReal ((mass j / mass i)^2 *
        (conductance (H.length (κ j)) (physicalTrimmingRadius (H.length (κ j)) b))⁻¹)) ≤
        nativeFixedCapAttachmentMajorant M k' hs' L' hL' d
          (nativeSourcePoint N.slices 0 k' 1 hs' (fun _ => L') (fun _ => hL') τ) := by
    subst k'
    subst L'
    let Γ := markedImage τ
    let lCap := classicalLift (Deck Γ) Γ.property.2
    let Cnative := N.native.core 0 ((D).cuspSet (U i)).card 1 hs'
      (fun _ => H.length (κ i)) (fun _ => hL') τ
    exact original_trimmed_nested_attachment_le_native_fixed_cap_majorant A T AC Cuts o X κ ho l
      p hp hY U hSide hGenus root hRoot i z hz hSimple hDisjoint hOne hOpen
      M hs' _ d b hb hsmall hπ hdb hlen lCap Cτ Cnative
  exact (hBound _ _ hs (x.property 0) hK hL ρ C).trans_eq hValue.symm

end WP.V5.Stage1.PruningAttachment
