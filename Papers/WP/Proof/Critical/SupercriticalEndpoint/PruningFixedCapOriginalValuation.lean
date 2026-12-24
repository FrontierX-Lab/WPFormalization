import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapOriginalTrimmedSum
import Papers.WP.Proof.Local.BorderedSource.ActualValuedCapMask
import Papers.WP.Proof.V5.ShortCurves.Proofs.CollarLifted.NativeRegularity

/-! The marked cap used for the original trimmed Q.7 sum is a point of
the original WP slice at its actual inherited cuff length. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

open Set
open scoped UpperHalfPlane MatrixGroups Classical ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreSL
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.WPSource WP.V5.Local.FN
open WP.V5.Spectral WP.V5.CutComponentFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.Geometry.HyperbolicCusps
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget

universe u v w z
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
local instance originalValuedCapDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance originalValuedCapFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X κ)
local notation "E" i => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X (fun _ : Fin 1 => κ i))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

private theorem original_native_inherited_waist_lengths
    (i : Fin r) (z : ℍ) (hz : z ∈ cutOpen l.group (E i))
    (hs : ∀ c ∈ E i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ E i, ∀ d ∈ E i, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (h : DeckRegularity (B).surface) :
    ∀ j, (nativeBoundary B hc h l (E i) hs hd z hz).lengths j = H.length (κ i) := by
  intro j
  let a := A.primitiveEquiv g n X (κ i)
  let c := primitiveEquiv (B).surface hc (B).curves l a
  have hEq : (E i) = {c} := by
    ext d
    simp [physicalCut,cutClasses,c,a]
  rw [nativeBoundary_lengths]
  let k := IntrinsicBoundary.physicalIndex l.group (E i) z hz hf hs hd j
  let q := boundaryComponentLift l.group (E i) hs hd z hz k
  let γ := cutLiftPrimitiveAxis l.group (E i) hs hd z hz q.val.1.val q.val.1.property
    q.val.2 q.property
  change Classes.length (pieceGroup l.group (E i) z)
    (Classes.classOf (pieceGroup l.group (E i) z) γ) = _
  rw [Classes.length_classOf]
  let c' : Classes.Primitive l.group := q.val.1.val
  have hq : c' ∈ (E i) := q.val.1.property
  have he : c' = c := Finset.mem_singleton.mp (hEq ▸ hq)
  change Classes.length l.group c' = _
  rw [he]
  exact (primitiveEquiv_length (B).surface hc (B).curves l a).trans (A.length_eq g n X _)

theorem exists_original_trimmed_nested_attachment_wp_majorant
    {hA : CompleteAmbient A} {SB : SourceBundle A hA} {W : ClassicalWPSource SB}
    {M : HuangBorderedModuliFamily.{u,v,w} G} (N : ClassicalBorderedWPSource W M)
    (p : Fin (D).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (U : Fin r → Finset (Fin (D).components))
    (hSide : ∀ i, (D).IsSide i (U i)) (hGen : ∀ i, (D).SideGenus (U i) 0)
    (root : Fin (D).components) (hRoot : ∀ i, root ∉ U i) (i : Fin r)
    (z : ℍ) (hz : z ∈ cutOpen l.group (E i))
    (hs : ∀ c ∈ E i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ E i, ∀ d ∈ E i, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hOne : (OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd).boundaries = 1)
    (hCusp : (OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd).cusps = ((D).cuspSet (U i)).card)
    (hPlanar : OriginalBD.geometricGenus l.group (E i) z hz hf hs hd = 0)
    (hOpen : sourceImage B hc l (E i) z = pruningBlock (Cuts.cut o X κ ho) (U i) \ pruningTrace A κ i)
    (d b : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hπ : b ≤ Real.pi / 6) (hdb : d ≤ b / 4) (hlen : ∀ j, H.length (κ j) ≤ d) :
    let k := ((D).cuspSet (U i)).card
    let L := H.length (κ i)
    let K := actualTrimmedAmbient l.group F b
    let mass (j : Fin r) := nativeSideMass A T AC o X κ l p (U j) K
    ∃ (hSt : Stable 0 (k + 1)) (ρ : MarkedRepresentation
      (W.typeData 0 (k + 1) hSt).referencePeripheral (carrierBoundaryLengths k (fun _ : Fin 1 => L))),
      let x := nativeSourcePoint N.slices 0 k 1 hSt (fun _ => L) (fun _ => H.length_pos (κ i)) ρ
      (∑ j ∈ (D).internalEdges (U i), ENNReal.ofReal ((mass j / mass i)^2 *
        (conductance (H.length (κ j)) (physicalTrimmingRadius (H.length (κ j)) b))⁻¹)) ≤
        nativeFixedCapAttachmentMajorant M k hSt L (H.length_pos (κ i)) d x := by
  intro k L K mass
  let x : Fin 1 → ℝ := fun _ => L
  let Q := OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd
  let _ : Finite (ParabolicCuspClass (pieceGroup l.group (E i) z)) :=
    finite_finiteCutCuspClasses l.group (E i) z hz hf
  let β : Fin Q.cusps ≃ ParabolicCuspClass (pieceGroup l.group (E i) z) :=
    (Finite.equivFinOfCardEq (by rfl)).symm
  have hk : 2 ≤ k := by
    have hB := LogCuspBudget.planar_side_vertex_budget (D) (T.cut_stable o) i (U i) (hSide i) (hGen i)
    have hn := Finset.card_pos.mpr (hSide i).1
    change 2 ≤ ((D).cuspSet (U i)).card
    omega
  have hSt : Stable 0 (k+1) := by unfold Stable; omega
  let q : Fin (Q.cusps + Q.boundaries) ≃ Fin (k+1) :=
    finCongr (congrArg₂ Nat.add hCusp hOne)
  let h := WP.V5.Stage1.CollarLifted.actual_sourceDeck_regularity (B).surface
  have hLen := original_native_inherited_waist_lengths A T AC X κ l i z hz hs hd h
  have hRead : carrierBoundaryLengths k x ∘ q =
      Fin.append (fun _ => 0) (nativeBoundary B hc h l (E i) hs hd z hz).lengths := by
    funext j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) j
    · have he : q (Fin.castAdd Q.boundaries a) = Fin.castAdd 1 (finCongr hCusp a) := by
        ext
        rfl
      rw [Function.comp_apply,he,carrierBoundaryLengths,Fin.append_left,Fin.append_left]
    · have he : q (Fin.natAdd Q.cusps a) = Fin.natAdd k (finCongr hOne a) := by
        apply Fin.ext
        change Q.cusps + (a : ℕ) = k + (a : ℕ)
        rw [hCusp]
      rw [Function.comp_apply,he,carrierBoundaryLengths,Fin.append_right,Fin.append_right,hLen]
  let Src := W.typeData 0 (k+1) hSt
  let pants : ReferencePants Src.reference Src.referencePeripheral
      (OriginalBD.geometricGenus l.group (E i) z hz hf hs hd) := hPlanar.symm ▸ Src.pants
  obtain ⟨_,ρ,Ccut,_,hImage⟩ := exists_native_labelled_marked_point B hc h l (E i) hs hd z hz
    β Src.reference Src.referencePeripheral pants q (carrierBoundaryLengths k x) hRead
  let lCap : SL2Lift (Deck (markedImage ρ)) := hImage.symm ▸ componentLift B h l (E i) z
  let Ccap := N.native.core 0 k 1 hSt x (fun _ => H.length_pos (κ i)) ρ
  refine ⟨hSt,ρ,?_⟩
  exact original_trimmed_nested_attachment_le_native_fixed_cap_majorant A T AC Cuts o X κ ho l
    p hp hY U hSide hGen root hRoot i z hz hs hd hOne hOpen M hSt _ d b hb hsmall hπ hdb hlen
    lCap Ccut Ccap

end WP.V5.Stage1.PruningAttachment
