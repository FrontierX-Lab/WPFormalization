import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapLabelledMoment
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapOriginalCuff

/-! The physical trimmed sum is bounded by the integrand of the very
same labelled WP product moment after moving its marked cap to the
cusp-first coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7500000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs WP.V5.EndpointCuts
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory

universe u v w z s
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
local instance invCapDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance invCapFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X κ)
local notation "E" i => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X (fun _ : Fin 1 => κ i))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

theorem original_trimmed_cap_bound_in_labelled_wp_product
    {hA : CompleteAmbient A} {SB : SourceBundle A hA} {W : ClassicalWPSource SB}
    {M : HuangBorderedModuliFamily.{u,v,w} G} (N : ClassicalBorderedWPSource W M)
    (I : ∀ (a k : ℕ) (hs : Stable 0 (a+k+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := k) (N.slices.typeSource 0 (a+k+1) hs))
    (hCap : ClosedPlanarBoundaryCapping)
    (hg : 1 ≤ g) (p : Fin (D).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (U : Fin r → Finset (Fin (D).components))
    (hSide : ∀ i, (D).IsSide i (U i)) (hGen : ∀ i, (D).SideGenus (U i) 0)
    (root : Fin (D).components) (hRoot : ∀ i, root ∉ U i) (i : Fin r)
    (z : ℍ) (hz : z ∈ cutOpen l.group (E i))
    (hs : ∀ c ∈ E i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ E i, ∀ d ∈ E i, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hOpen : sourceImage B hc l (E i) z = pruningBlock (Cuts.cut o X κ ho) (U i) \ pruningTrace A κ i)
    (d b : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hπ : b ≤ Real.pi / 6) (hdb : d ≤ b / 4) (hd₁ : d ≤ 1) (hlen : ∀ j, H.length (κ j) ≤ d)
    (σ : Equiv.Perm (Fin (((D).cuspSet (U i)).card+1))) :
    let k := ((D).cuspSet (U i)).card
    let L := H.length (κ i)
    let hL := H.length_pos (κ i)
    let V := carrierBoundaryLengths k (fun _ : Fin 1 => L)
    let hV := carrier_lengths_nonnegative k (fun _ : Fin 1 => L) (fun _ => hL)
    let K := actualTrimmedAmbient l.group F b
    let mass (j : Fin r) := nativeSideMass A T AC o X κ l p (U j) K
    let Q := finiteCutQuotientSurface l.group hf (E i) hs hd z hz
    ∃ (C : ℝ) (_ : 0 < C) (st : Stable 0 (k+1))
      (e : G.Moduli 0 (k+1) V ≃ᵐ G.Moduli 0 (k+1) (V ∘ σ)),
      let μ := G.wpMeasure 0 (k+1) (V ∘ σ)
      let weight := nativeFixedCapAttachmentMajorant M k st L hL d ∘ e.symm
      MeasurePreserving e (G.wpMeasure 0 (k+1) V) μ ∧ Measurable weight ∧
      (∀ τ : MarkedRepresentation (W.typeData 0 (k+1) st).referencePeripheral (V ∘ σ),
        CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage τ) →
        (∑ j ∈ (D).internalEdges (U i), ENNReal.ofReal ((mass j / mass i)^2 *
          (conductance (H.length (κ j)) (physicalTrimmingRadius (H.length (κ j)) b))⁻¹)) ≤
          weight ((N.slices.typeSource 0 (k+1) st).toOriginal (V ∘ σ) (fun j => hV (σ j)) (toModuli τ))) ∧
      ∀ {Z : Type s} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν],
        (∫⁻ y, weight y.1 ∂μ.prod ν) ≤ μ univ * ν univ * ENNReal.ofReal (C*d) := by
  intro k L hL V hV K mass Q
  have hk : 2 ≤ k := by
    have hB := WP.V5.Stage1.LogCuspBudget.planar_side_vertex_budget D (T.cut_stable o)
      i (U i) (hSide i) (hGen i)
    have hn := Finset.card_pos.mpr (hSide i).1
    change 2 ≤ ((D).cuspSet (U i)).card
    omega
  have st : Stable 0 (k+1) := by unfold Stable; omega
  have hOne := original_native_separating_waist_has_one_cuff A T AC Cuts o X κ ho l
    hg i (U i) (hSide i) (hGen i) z hz hs hd
  obtain ⟨C,hC,hProduct⟩ :=
    original_fixed_cap_labelled_product_moment_with_inverse_coordinates N I hCap
  obtain ⟨e,hMP,_,hInverse,hMeas,hBound⟩ :=
    hProduct k hk st L hL d (hlen i) hd₁ σ
  refine ⟨C,hC,st,e,hMP,hMeas,?_,hBound⟩
  intro τ Cτ
  obtain ⟨ρ,Ccut,hPoint⟩ := hInverse Q τ Cτ
  let x : Fin 1 → ℝ := fun _ => L
  let Xcap := nativeSourcePoint N.slices 0 k 1 st x (fun _ => hL) ρ
  let Γ := markedImage ρ
  let lCap := classicalLift (Deck Γ) Γ.property.2
  let Ccap := N.native.core 0 k 1 st x (fun _ => hL) ρ
  have hWeight := original_trimmed_nested_attachment_le_native_fixed_cap_majorant A T AC
    Cuts o X κ ho l p hp hY U hSide hGen root hRoot i z hz hs hd hOne hOpen
    M st Xcap d b hb hsmall hπ hdb hlen lCap Ccut Ccap
  have hX : Xcap = e.symm ((N.slices.typeSource 0 (k+1) st).toOriginal
      (V ∘ σ) (fun j => hV (σ j)) (toModuli τ)) := hPoint
  exact hWeight.trans_eq (congrArg (nativeFixedCapAttachmentMajorant M k st L hL d) hX)

end WP.V5.Stage1.PruningAttachment
