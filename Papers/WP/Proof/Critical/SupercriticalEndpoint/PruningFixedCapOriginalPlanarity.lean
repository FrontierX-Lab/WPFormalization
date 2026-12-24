import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapOriginalValuation

/-! The full area of the actual one-waist cap is the sum of the actual
fine branch areas. Its genus is then forced by the cusp and cuff counts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups Classical ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory RegionCompletion
open WP.V5.Stage1.RetainedCapBudget WP.V5.Stage1.FermiCollar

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
local instance originalCapPlanarityDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance originalCapPlanarityFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X κ)
local notation "E" i => cutClasses (BorderedGeometry.surface B) hc (BorderedGeometry.curves B) l
  (physicalCut A X (fun _ : Fin 1 => κ i))
local notation "hf" => source_lift_finite_area (BorderedGeometry.surface B) hc l

theorem original_native_cap_full_area
    (p : Fin (D).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (i : Fin r) (U : Finset (Fin (D).components))
    (hU : (D).IsSide i U) (hGen : (D).SideGenus U 0)
    (z : ℍ) (hz : z ∈ cutOpen l.group (E i))
    (hOpen : sourceImage B hc l (E i) z = pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i) :
    (canonicalArea (pieceGroup l.group (E i) z) (pieceDomain l.group (E i) z) univ).toReal =
      2*Real.pi * ((((D).cuspSet U).card : ℝ) - 1) := by
  let φ := sourceIsometry (B).surface hc l
  let K := complement l.group F
  let f : Fin 1 → H.Primitive g n X := fun _ => κ i
  obtain ⟨oi,hoi,_⟩ := T.orbit_partition X f (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => T.orbit_simple o X κ ho i) (fun a b hab => (hab (Subsingleton.elim a b)).elim)
  obtain ⟨_,y,hy,_,hCoarse,hMask⟩ :=
    exists_original_single_waist_cap_with_native_mask_mass_and_region A T AC Cuts o X κ ho l
      p hp hY i U hU oi hoi
  have hImage : ambientComponentImage l.group (E i) z = ambientComponentImage l.group (E i) y :=
    (Set.image_injective.mpr φ.injective) (hOpen.trans hCoarse.symm)
  have hFMeas := (MarkedCut.cutTrace_closed l.group F).measurableSet
  have hFNull := MarkedCut.cutTrace_area_zero l.group F
  have hFull (S : Finset (Classes.Primitive l.group)) (x : ℍ) (hx : x ∈ cutOpen l.group S) :
      let μ := canonicalArea (pieceGroup l.group S x) (pieceDomain l.group S x)
      let q := closedPieceAmbientMap l.group S x
      μ (q ⁻¹' K) = μ univ := by
    intro μ q
    have hMp := actual_closed_cut_measurePreserving l.group S x hx
    have hQ : μ (q ⁻¹' cutTrace l.group F) = 0 := by
      rw [hMp.measure_preimage hFMeas.nullMeasurableSet]
      exact le_antisymm ((Measure.restrict_le_self _).trans_eq hFNull) zero_le
    change μ (q ⁻¹' (cutTrace l.group F)ᶜ) = _
    rw [preimage_compl,compl_eq_univ_sdiff]
    exact measure_sdiff_null hQ
  have hCap := hMask K hFMeas.compl subset_rfl
  rw [hFull (E i) y hy] at hCap
  have hMass : nativeSideMass A T AC o X κ l p U K =
      (∑ a ∈ U, canonicalArea (pieceGroup l.group F (p a)) (pieceDomain l.group F (p a)) univ).toReal := by
    unfold nativeSideMass
    exact congrArg ENNReal.toReal (Finset.sum_congr rfl (fun a _ => hFull F (p a) (hp a)))
  have hArea : canonicalArea (pieceGroup l.group (E i) z) (pieceDomain l.group (E i) z) univ =
      canonicalArea (pieceGroup l.group (E i) y) (pieceDomain l.group (E i) y) univ := by
    rw [← canonical_area_interior l.group (E i) z hz,
      ← canonical_area_interior l.group (E i) y hy,hImage]
  have hCard : (2 : ℝ) ≤ (((D).cuspSet U).card : ℝ) := by
    have h := LogCuspBudget.planar_side_vertex_budget (D) (T.cut_stable o) i U hU hGen
    have hn := Finset.card_pos.mpr hU.1
    exact_mod_cast (show 2 ≤ ((D).cuspSet U).card by omega)
  rw [hArea,hCap,hMass,(SourceBranchArea.original_native_planar_branch_area A T AC Cuts o X κ ho l
    p hp hY i U hU hGen).1,ENNReal.toReal_ofReal (mul_nonneg (by positivity) (by linarith))]

theorem original_native_cap_planar_from_cusp_and_cuff
    (p : Fin (D).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((Cuts.cut o X κ ho).piece c).point '' intrinsicInterior ((Cuts.cut o X κ ho).piece c).model)
    (i : Fin r) (U : Finset (Fin (D).components)) (hU : (D).IsSide i U) (hGen : (D).SideGenus U 0)
    (z : ℍ) (hz : z ∈ cutOpen l.group (E i))
    (hs : ∀ c ∈ E i, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hd : ∀ c ∈ E i, ∀ d ∈ E i, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (hOne : (OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd).boundaries = 1)
    (hCusps : (OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd).cusps = ((D).cuspSet U).card)
    (hOpen : sourceImage B hc l (E i) z = pruningBlock (Cuts.cut o X κ ho) U \ pruningTrace A κ i) :
    OriginalBD.geometricGenus l.group (E i) z hz hf hs hd = 0 := by
  let B₀ := OriginalBD.borderedGeometry l.group (E i) z hz hf hs hd
  have hA : (B₀.surface.area univ).toReal = 2*Real.pi * ((((D).cuspSet U).card : ℝ) - 1) :=
    original_native_cap_full_area A T AC Cuts o X κ ho l p hp hY i U hU hGen z hz hOpen
  rw [B₀.gauss_bonnet,ENNReal.toReal_ofReal (by positivity)] at hA
  have hA' := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hA
  have hEuler := B₀.euler_eq
  change B₀.boundaries = 1 at hOne
  change B₀.cusps = ((D).cuspSet U).card at hCusps
  rw [hOne,hCusps] at hEuler
  have hN : B₀.negativeEuler + 1 = ((D).cuspSet U).card := by
    exact_mod_cast (show (B₀.negativeEuler : ℝ) + 1 = (((D).cuspSet U).card : ℝ) by linarith)
  change B₀.genus = 0
  omega

end WP.V5.Stage1.PruningAttachment
