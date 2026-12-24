import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAmbientMask
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningAttachmentLeafTrace

/-! The lower bound needed in the fixed-positive cap comparison on the
actual simultaneous collar trimming of the original planar branch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.PreassignedCut WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain GlobalFactory
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.RetainedCapBudget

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
local instance capAmbientTrimDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance capAmbientTrimFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X κ)
local notation "D" => Cuts.cut o X κ ho

/-- The original planar branch's actual outer cut cap has the same
masked area as the fine chambers and retains at least half its original
area under the simultaneous collar mask. -/
theorem exists_original_single_waist_cap_with_half_trimmed_mass
    (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      ((D).piece c).point '' intrinsicInterior ((D).piece c).model)
    (i : Fin r) (U : Finset (Fin (T.cut o).components))
    (hU : (T.cut o).IsSide i U) (hPlanar : (T.cut o).SideGenus U 0)
    (o' : T.Orbit g n 1) (ho' : T.orbitMem o' X (fun _ => κ i))
    (b d : ℝ) (hb : 0 ≤ b) (hsmall : b ≤ (2 * Real.exp 1)⁻¹)
    (hπ : b ≤ Real.pi / 6) (hdb : d ≤ b / 4) (hlen : ∀ j, H.length (κ j) ≤ d) :
    let E := cutClasses (B).surface hc (B).curves l (physicalCut A X (fun _ : Fin 1 => κ i))
    let K := actualTrimmedAmbient l.group F b
    ∃ (c : Fin (T.cut o').components) (z : ℍ) (_hz : z ∈ cutOpen l.group E),
      sourceImage B hc l E z = pruningPieceInterior (Cuts.cut o' X (fun _ => κ i) ho') c ∧
      let mass := (canonicalArea (pieceGroup l.group E z) (pieceDomain l.group E z)
        ((closedPieceAmbientMap l.group E z) ⁻¹' K)).toReal
      mass = nativeSideMass A T AC o X κ l p U K ∧
      Real.pi * ((((T.cut o).cuspSet U).card : ℝ) - 1) ≤ mass := by
  obtain ⟨c,z,hz,hImg,hMass⟩ := exists_original_single_waist_cap_with_native_mask_mass
    A T AC Cuts o X κ ho l p hp hY i U hU o' ho'
  let K := actualTrimmedAmbient l.group F b
  have hLen : ∀ γ ∈ F, Classes.length l.group γ < b := by
    intro γ hγ
    obtain ⟨η,hη,rfl⟩ := Finset.mem_map.mp hγ
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hη
    simp only [Equiv.toEmbedding_apply]
    rw [CoherentLift.primitiveEquiv_length,A.length_eq]
    linarith [H.length_pos (κ j),hlen j]
  have hEq := hMass K (actualTrimmedAmbient_measurable l.group F b)
    (actual_trimmed_ambient_subset_cut_complement l.group F b hLen)
  refine ⟨c,z,hz,hImg,hEq,?_⟩
  rw [hEq]
  let m : ℝ := ((T.cut o).cuspSet U).card
  have hCard : 2 ≤ ((T.cut o).cuspSet U).card := by
    have hB := LogCuspBudget.planar_side_vertex_budget (T.cut o) (T.cut_stable o) i U hU hPlanar
    have hPos := Finset.card_pos.mpr hU.1
    omega
  have hm : 2 ≤ m := by
    change (2 : ℝ) ≤ (((T.cut o).cuspSet U).card : ℝ)
    exact_mod_cast hCard
  have hLoss : 3 * b / Real.pi ≤ 1 / 2 := (div_le_iff₀ Real.pi_pos).mpr (by linarith)
  have hHalf : (1/2 : ℝ) ≤ 1 - 3 * b / Real.pi := by linarith
  have hNonneg : 0 ≤ 2 * Real.pi * (m - 1) := mul_nonneg (by positivity) (by linarith)
  calc
    Real.pi * (m-1) = (1/2) * (2 * Real.pi * (m-1)) := by ring
    _ ≤ (1 - 3*b/Real.pi) * (2 * Real.pi * (m-1)) :=
      mul_le_mul_of_nonneg_right hHalf hNonneg
    _ ≤ nativeSideMass A T AC o X κ l p U K :=
      native_trimmed_planar_cap_mass_lower T A AC Cuts o X κ ho l p hp hY i U hU hPlanar
        b d hb hdb hsmall hlen

end WP.V5.Stage1.PruningAttachment
