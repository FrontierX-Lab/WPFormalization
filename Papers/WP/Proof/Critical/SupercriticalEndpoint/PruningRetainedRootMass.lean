import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRetainedGoodEvent
import Papers.WP.Proof.Spectral.Supercritical.NativeRetainedStar.Native

/-! The root mass parameter in the original retained star and its lower bound. -/

noncomputable section
set_option autoImplicit false
universe u v w z
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.PruningRetainedGoodEvent
open Set MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.PruningRetainedArea WP.V5.Stage1.NativeRetainedStar
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.V5.Stage1.RetainedCapBudget
open WP.V5.Stage1.FermiCollar

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u, v, w, z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (kappa : Fin k → H.Primitive g n X) (ho : T.orbitMem o X kappa)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance retainedRootDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance retainedRootFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
local notation "F" => cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)
local notation "pieces" => CutComponentRealization.piece (Cuts.cut o X kappa ho)

/-- The numerical mass of the retained star's root is at least half the
original total trimmed area on the same WP good event. -/
theorem native_retained_root_mass_ge_half_of_not_mem
    (hg : 1 ≤ g) (p : Fin (T.cut o).components → ℍ) (hp : ∀ c, p c ∈ cutOpen l.group F)
    (hY : ∀ c, sourceImage B hc l F (p c) =
      (pieces c).point '' intrinsicInterior (pieces c).model)
    (U : Fin k → Finset (Fin (T.cut o).components)) (b tau delta : ℝ) (hb : 0 ≤ b)
    (hsmall : b ≤ (2 * Real.exp 1)⁻¹) (hbπ : b ≤ Real.pi / 3) (hδ : delta ≤ b / 4)
    (hlen : ∀ e, H.length (kappa e) ≤ delta)
    (hside : ∀ e, (T.cut o).IsSide e (U e)) (hgen : ∀ e, (T.cut o).SideGenus (U e) 0)
    (hlabel : ∀ e, H.planarSide (kappa e) = some ((T.cut o).cuspSet (U e)))
    (hbad : X ∉ retainedBudgetBadEvent T g n tau delta) :
    (OrbitSurface.area l.group (actualTrimmedAmbient l.group F b)).toReal / 2 ≤
      nativeRetainedRootMass A T AC o X kappa l p U b tau := by
  let K := actualTrimmedAmbient l.group F b
  have hfull := actual_retained_full_area_le_half_trimmed_of_not_mem T A AC Cuts o X kappa ho l
    hg p hp hY U b tau delta hb hsmall hbπ hδ hlen hside hgen hlabel (fun h => hbad (Or.inr h))
  have hmono : selectedNativeCapMass A T AC o X kappa l p U K b tau ≤
      ∑ e ∈ retainedSourceEdges A T AC o X kappa l p U K b tau,
        nativeSideMass A T AC o X kappa l p (U e) univ := by
    unfold selectedNativeCapMass
    apply Finset.sum_le_sum
    intro e _
    obtain ⟨harea, hmask⟩ := SourceBranchArea.original_native_planar_branch_area
      A T AC Cuts o X kappa ho l p hp hY e (U e) (hside e) (hgen e)
    unfold nativeSideMass
    simp only [preimage_univ]
    rw [harea]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmask K)
  have hbound := hmono.trans hfull
  change (OrbitSurface.area l.group K).toReal / 2 ≤
    (OrbitSurface.area l.group K).toReal - selectedNativeCapMass A T AC o X kappa l p U K b tau
  linarith

end WP.V5.Stage1.PruningRetainedGoodEvent
