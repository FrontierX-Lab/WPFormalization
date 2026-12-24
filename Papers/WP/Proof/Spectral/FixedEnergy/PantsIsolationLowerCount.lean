import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionDeletion
import Papers.WP.Proof.Spectral.FixedEnergy.IsolatedPantsLowerCount
import Papers.WP.Proof.Spectral.CriticalMatching.NativePantsBoundaryPeriod.OriginalLeafTrials

/-! The actual deterministic lower count after collision deletion in Appendix V. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Representation WP.V5.Local.CoreSL
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.NativePantsBoundaryPeriod
open WP.V5.PreassignedCut WP.V5.Spectral.FunnelEnergyProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Task2.CriticalMoving.PartialSpectral
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- All original waist candidates in the compact physical window and below
the buffered model energy contribute to the lower spectral count up to the
proved collision deletion bound and the one-dimensional constant space. -/
theorem original_pants_lower_count_after_collision_deletion
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    {SB : SourceBundle A AC.complete_domain} {W₀ : ClassicalWPSource SB}
    (S₀ : ClassicalBorderedSlices W₀) (F₀ : ActualFunnelFamily) (stable03 : WP.Stable 0 3)
    (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val 3) (pants₀ : ReferencePants R₀ P₀ 0)
    (d S t η : ℝ) (hd : 0 < d) (ht : 0 < t) (ht4 : t < 1 / 4) (hη : 0 < η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (g n k : ℕ) (o : T.Orbit g n k)
      (X : G.Moduli g n (fun _ => 0)) (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
      (_hB : DeckRegularity (A.model g n X).surface)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    ∀ (β : ∀ Y : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)
      (leaf : Fin k → Fin (T.cut o).components) (_hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
      (_hwaist : ∀ i, H.length (κ i) ∈ Icc d S)
      (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph l.group))
      (_hnc : ¬IsCompact (univ : Set (ActualPDE.Surface l.group)))
      (_hβ : ∀ i, modelEnergy (H.length (κ i)) ≤ t - η),
      Nat.ceil (2 * L / Real.pi) + 3 ≤ g →
      (k : ℝ≥0∞) ≤ ActualOperator.lowEnergyMeasure l.group hG {e | e.val ≤ t} + 1 +
        pantsCollisionDeletionMajorant A T AC X β L := by
  obtain ⟨R,hR,hTrials⟩ := source_uniform_original_pants_leaf_trials S₀ F₀ stable03 T AC Cuts
    d S hd (η / 2) (by positivity)
  obtain ⟨L,hL,hIsolation⟩ :=
    original_pants_isolation_after_collision_deletion A T AC Cuts R₀ P₀ pants₀ d S (R + 1) hd
      (by positivity)
  refine ⟨L,hL,?_⟩
  dsimp only
  intro g n k o X κ hκ hB l β leaf hleaf hwaist hG hnc hβ hg
  let B := A.model g n X
  let hc := AC.complete_domain g n X
  let _ := source_lift_discrete B.surface l
  let _ := source_lift_free B.surface l
  let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
  classical
  choose p hp hY hCompletion hTrial using fun i =>
    hTrials g n k o X κ hκ hB l leaf hleaf i (hwaist i)
  obtain ⟨j,sel,_hsel,hEmbed,hLoss⟩ :=
    hIsolation g n k o X κ hκ hB l β leaf hleaf hwaist p hp hY hg
  obtain ⟨hinj,hdis⟩ :=
    (joint_projection_injective_iff l.group (fun _ : Fin j => F) (p ∘ sel) (fun _ => R + 1)).mp hEmbed
  let _ : IsFiniteMeasure (ActualPDE.surfaceArea l.group) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area B.surface hc l)⟩
  have hCount := budgeted_isolated_pants_lower_count l.group hG hnc t (η / 2) R ht ht4 (by positivity)
    (fun i : Fin j => modelEnergy (H.length (κ (sel i)))) (fun i => by linarith [hβ (sel i)])
    (fun _ => F) (p ∘ sel) (fun i => hTrial (sel i)) hinj hdis
  have hJ : (j : ℝ≥0∞) ≤ ((j - 1 : ℕ) : ℝ≥0∞) + 1 := by
    exact_mod_cast (show j ≤ j - 1 + 1 by omega)
  have hJ' := hJ.trans (add_le_add hCount (le_refl (1 : ℝ≥0∞)))
  exact hLoss.trans (add_le_add hJ' le_rfl)

end WP.V5.Stage1.FixedEnergy
