import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionSharpDeletion
import Papers.WP.Proof.Spectral.FixedEnergy.PantsCrossingDeletion
import Papers.WP.Proof.Geometry.CoherentSL.SourceWithLift

/-! The original fixed-energy pants deletion, including both crossing and collar failures. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.CarrierCount
open WP.V5.Stage1.SourceBranchArea WP.V5.Spectral WP.Critical.PrimitivePacking
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.Stage1.TrueCutRecording
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators Asymptotics Classical _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n : ℕ}
  (β : ∀ Y : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)
  (X : G.Moduli g n (fun _ => 0))

private abbrev crossingPantsDeletionMajorantAtLift (S : ℝ)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass l.group) : ℝ≥0∞ :=
  let M := Nat.ceil (2 * S / Real.pi) + 2
  let C := (primitiveCountBound (4 * Real.pi * (2 * S / Real.pi)) S)^2 * M.factorial
  (C : ℝ≥0∞) * ∑ t : IntersectingCarrierType M,
    actualFixedTypeMarkedCountAtLift A T AC.complete_domain
      t.val.1.val t.val.2.1.val t.val.2.2.val (4*S) X l labels

private def crossingPantsDeletionMajorant (S : ℝ) : ℝ≥0∞ :=
  let M := Nat.ceil (2 * S / Real.pi) + 2
  let C := (primitiveCountBound (4 * Real.pi * (2 * S / Real.pi)) S)^2 * M.factorial
  (C : ℝ≥0∞) * ∑ t : IntersectingCarrierType M,
    actualFixedTypeMarkedCount A T AC.complete_domain β
      t.val.1.val t.val.2.1.val t.val.2.2.val (4*S) X

/-- The two deletion counts for explicit labels on the same coherent lift. -/
def fixedWindowPantsDeletionMajorantAtLift (S R : ℝ)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass l.group) : ℝ≥0∞ :=
  crossingPantsDeletionMajorantAtLift A T AC X S l labels +
    sharpPantsCollisionDeletionMajorantAtLift A T AC X S R l labels

/-- A Borel count budget for the two deletions in the original fixed waist
window. The collar-collision term uses the exact (4S+8R+1) cutoff. -/
def fixedWindowPantsDeletionMajorant (S R : ℝ) : ℝ≥0∞ :=
  crossingPantsDeletionMajorant A T AC β X S + sharpPantsCollisionDeletionMajorant A T AC β X S R

variable (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local instance fixedIsolationDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance fixedIsolationFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

/-- Starting from the original pants in any fixed short window, the
marked budget pays for a subfamily whose actual radius-R neighborhoods
are individually embedded and pairwise disjoint. -/
private theorem original_fixed_window_pants_isolation_at_classical_lift
    (RG : MulticurveRestrictionGeometry G H T)
    (BG : ∀ (B₀ : BorderedGeometry.{u,w}) (D : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ D ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ D) ∧
        Nonempty (BorderedPeripheralClassics B₀ D))
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (hg : 4 ≤ g) (hgS : Nat.ceil (2*S/Real.pi)+3 ≤ g)
    (candidates : Finset (H.Primitive g n X)) (hCandidates : candidates ⊆ H.shortPlanar X 2 S) :
    ∃ (k : ℕ) (κ : Fin k → H.Primitive g n X) (o : T.Orbit g n k)
      (hκ : T.orbitMem o X κ) (leaf : Fin k → Fin (T.cut o).components) (p : Fin k → ℍ),
      let F := cutClasses (B).surface hc (B).curves l (physicalCut A X κ)
      let Q := CutComponentRealization.piece (Cuts.cut o X κ hκ)
      (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
      (∀ i, p i ∈ cutOpen l.group F) ∧
      (∀ i, sourceImage B hc l F (p i) = (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model) ∧
      ∃ (j : ℕ) (sel : Fin j ↪ Fin k),
        (∀ i, κ (sel i) ∈ candidates) ∧
        Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin j => F) (p ∘ sel) (fun _ => R)) ∧
        (candidates.card : ℝ≥0∞) ≤ (j : ℝ≥0∞) + fixedWindowPantsDeletionMajorant A T AC β X S R := by
  obtain ⟨k,κ,o,hκ,hKept,hLeaf,hCard⟩ :=
    crossing_trimmed_pants_orbit T X S (by omega) candidates hCandidates
  choose leaf hleaf using hLeaf
  obtain ⟨base,hbase,hImage,_⟩ := exists_original_native_area_family A T AC Cuts o X κ hκ l
  have hMember (i : Fin k) : κ i ∈ candidates :=
    (Finset.mem_sdiff.mp ((hKept (κ i)).mpr ⟨i,rfl⟩)).1
  have hLen (i : Fin k) : H.length (κ i) ≤ S :=
    ((H.mem_shortPlanar X 2 S (κ i)).mp (hCandidates (hMember i))).1
  obtain ⟨j,sel,hEmb,hLoss⟩ :=
    original_pants_isolation_after_sharp_collision_deletion A T AC Cuts β X o κ hκ l
      RG hg leaf hleaf (base ∘ leaf) (fun i => hbase (leaf i)) (fun i => hImage (leaf i))
      S R hS hR hLen
  refine ⟨k,κ,o,hκ,leaf,base ∘ leaf,hleaf,fun i => hbase (leaf i),
    fun i => hImage (leaf i),j,sel,fun i => hMember (sel i),hEmb,?_⟩
  have hCross : (Nat.card (IntersectingPantsPair T X S) : ℝ≥0∞) ≤
      crossingPantsDeletionMajorant A T AC β X S :=
    actual_intersecting_pants_pair_count_le A T AC Cuts X β BG S hgS
  have hCount : (candidates.card : ℝ≥0∞) ≤ (k : ℝ≥0∞) +
      (Nat.card (IntersectingPantsPair T X S) : ℝ≥0∞) := by exact_mod_cast hCard
  calc
    _ ≤ (k : ℝ≥0∞) + (Nat.card (IntersectingPantsPair T X S) : ℝ≥0∞) := hCount
    _ ≤ ((j : ℝ≥0∞) + sharpPantsCollisionDeletionMajorant A T AC β X S R) +
        crossingPantsDeletionMajorant A T AC β X S := add_le_add hLoss hCross
    _ = _ := by simp only [fixedWindowPantsDeletionMajorant]; ac_rfl

private abbrev CoherentLiftExistence (S : QuotientSurface.{u}) : Prop :=
  ∃ σ : sourceDeck S →* SL(2, ℝ), ∀ a : sourceDeck S,
    (QuotientGroup.mk (σ a) : PSL2) = (a : PSL2)

/-- Isolate the original pants under the same universal choices of cusp labels.
The coherent-lift certificate is supplied by the proof and fixes only the
same label carrier used to read the two deletion counts. -/
theorem original_fixed_window_pants_isolation
    (RG : MulticurveRestrictionGeometry G H T)
    (BG : ∀ (B₀ : BorderedGeometry.{u,w}) (D : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ D ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ D) ∧
        Nonempty (BorderedPeripheralClassics B₀ D))
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R)
    (hg : 4 ≤ g) (hgS : Nat.ceil (2 * S / Real.pi) + 3 ≤ g)
    (candidates : Finset (H.Primitive g n X)) (hCandidates : candidates ⊆ H.shortPlanar X 2 S) :
    ∃ hLift : ∀ Y : G.Moduli g n (fun _ => 0), CoherentLiftExistence (A.model g n Y).surface,
      ∀ labels : ∀ Y : G.Moduli g n (fun _ => 0),
        Fin n ≃ ParabolicCuspClass (liftFromExistence _ (hLift Y)).group,
      ∃ (k : ℕ) (κ : Fin k → H.Primitive g n X) (o : T.Orbit g n k)
        (hκ : T.orbitMem o X κ) (leaf : Fin k → Fin (T.cut o).components) (p : Fin k → ℍ),
        let F := cutClasses (B).surface hc (B).curves l (physicalCut A X κ)
        let Q := CutComponentRealization.piece (Cuts.cut o X κ hκ)
        (∀ i, PantsLeafData (T.cut o) i (leaf i)) ∧
        (∀ i, p i ∈ cutOpen l.group F) ∧
        (∀ i, sourceImage B hc l F (p i) =
          (Q (leaf i)).point '' intrinsicInterior (Q (leaf i)).model) ∧
        ∃ (j : ℕ) (sel : Fin j ↪ Fin k),
          (∀ i, κ (sel i) ∈ candidates) ∧
          Function.Injective
            (jointNeighborhoodProjection l.group (fun _ : Fin j => F) (p ∘ sel) (fun _ => R)) ∧
          (candidates.card : ℝ≥0∞) ≤ (j : ℝ≥0∞) +
            fixedWindowPantsDeletionMajorantAtLift A T AC X S R
              (liftFromExistence _ (hLift X)) (labels X) := by
  refine ⟨fun Y => exists_real_lifting_hom_of_lift (chosenSourceLift (A.model g n Y).surface), ?_⟩
  intro labels
  exact original_fixed_window_pants_isolation_at_classical_lift A T AC Cuts labels X l
    RG BG S R hS hR hg hgS candidates hCandidates

variable {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
  (S₀ : ClassicalBorderedSlices W₀)

include S₀ in
private theorem crossing_pants_deletion_majorant_measurable
    (hg : 4 ≤ g) (hs : WP.Stable g n)
    (hLabels : SourceLabelsAgree A AC.complete_domain β W₀ hs) (S : ℝ) :
    Measurable (fun Y => crossingPantsDeletionMajorant A T AC β Y S) := by
  unfold crossingPantsDeletionMajorant
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro t _
  exact actual_fixed_type_marked_count_measurable A T AC β W₀ S₀ hs hLabels
    (by intro h; have hh := congrArg Prod.fst h; omega)
    (by intro h; have hh := congrArg Prod.fst h; omega) _ _ _ _

include S₀ in
private theorem fixed_window_pants_deletion_majorant_measurable_at_classical_lift
    (hg : 4 ≤ g) (hs : WP.Stable g n)
    (hLabels : SourceLabelsAgree A AC.complete_domain β W₀ hs) (S R : ℝ) :
    Measurable (fun Y => fixedWindowPantsDeletionMajorant A T AC β Y S R) :=
  (crossing_pants_deletion_majorant_measurable A T AC β W₀ S₀ hg hs hLabels S).add
    (sharp_pants_collision_deletion_majorant_measurable A T AC β W₀ S₀ hg hs hLabels S R)

include S₀ in
/-- The single Borel budget used by the fixed-window deletion has finite
eventual expectation and costs little-o of the original microscopic scale. -/
private theorem sublinear_fixed_window_pants_deletion_majorant_isLittleO_at_classical_lift
    {ι : Type*} {ℓ : Filter ι} (gs ns : ι → ℕ)
    (hg : Tendsto gs ℓ atTop) (hn : Tendsto ns ℓ atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) ℓ (𝓝 0))
    (b : ∀ i (Y : G.Moduli (gs i) (ns i) (fun _ => 0)),
      Fin (ns i) ≃ ParabolicCuspClass (chosenSourceLift (A.model (gs i) (ns i) Y).surface).group)
    (hLabels : ∀ i hs, SourceLabelsAgree A AC.complete_domain (b i) W₀ hs)
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    (∀ᶠ i in ℓ, (∫⁻ Y, fixedWindowPantsDeletionMajorant A T AC (b i) Y S R
      ∂wpProbability G (gs i) (ns i)) ≠ ⊤) ∧
    ((fun i => (∫⁻ Y, fixedWindowPantsDeletionMajorant A T AC (b i) Y S R
      ∂wpProbability G (gs i) (ns i)).toReal) =o[ℓ] (fun i => (ns i : ℝ) ^ 2 / (gs i : ℝ))) := by
  let C := (primitiveCountBound (4 * Real.pi * (2 * S / Real.pi)) S)^2 *
    (Nat.ceil (2 * S / Real.pi)+2).factorial
  let collision (i : ι) :=
    ∫⁻ Y, sharpPantsCollisionDeletionMajorant A T AC (b i) Y S R ∂wpProbability G (gs i) (ns i)
  let crossing (i : ι) :=
    ∫⁻ Y, crossingPantsDeletionMajorant A T AC (b i) Y S ∂wpProbability G (gs i) (ns i)
  let total (i : ι) :=
    ∫⁻ Y, fixedWindowPantsDeletionMajorant A T AC (b i) Y S R ∂wpProbability G (gs i) (ns i)
  have hCross := sublinear_marked_carrier_majorant_isLittleO A T AC W₀ S₀ gs ns hg hn hd b hLabels S hS C
    (fun i Y => crossingPantsDeletionMajorant A T AC (b i) Y S) (Eventually.of_forall (fun _ _ => le_rfl))
  have hCollision := sublinear_sharp_pants_collision_deletion_majorant_isLittleO A T AC W₀ S₀
    gs ns hg hn hd b hLabels S R hS hR
  have hSum : ∀ᶠ i in ℓ, total i = crossing i + collision i := by
    filter_upwards [hg.eventually_ge_atTop 4] with i hgi
    let hst : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    dsimp only [total,crossing,collision,fixedWindowPantsDeletionMajorant]
    rw [lintegral_add_left (crossing_pants_deletion_majorant_measurable A T AC (b i) W₀ S₀ hgi hst
      (hLabels i hst) S)]
  refine ⟨?_,?_⟩
  · filter_upwards [hSum,hCross.1,hCollision.1] with i hi hCrossFinite hh
    change total i ≠ ⊤
    rw [hi]
    exact ENNReal.add_ne_top.mpr ⟨hCrossFinite,hh⟩
  · have hAdd := hCross.2.add hCollision.2
    apply hAdd.congr' ?_ EventuallyEq.rfl
    filter_upwards [hSum,hCross.1,hCollision.1] with i hi hCrossFinite hh
    change (crossing i).toReal + (collision i).toReal = (total i).toReal
    rw [hi,ENNReal.toReal_add hCrossFinite hh]

private abbrev windowLabelsAgreeAtLift {g n : ℕ}
    (L : ∀ Y : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n Y).surface))
    (labels : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L Y).group)
    (hs : WP.Stable g n) : Prop :=
  ∀ Y j, ∃ q : sourceDeck (A.model g n Y).surface,
    let a : PSL2 := ((L Y).equivalence (cuspClassPrimitive (L Y).group (labels Y j)).val).val
    let b : PSL2 := ((W₀.typeData g n hs).sourceCusps Y).peripheral.generator j
    a = q.val * b * q.val⁻¹ ∨ a = q.val * b⁻¹ * q.val⁻¹

include S₀ in
/-- The deletion budget is Borel on the same WP curves and original cusp labels. -/
theorem fixed_window_pants_deletion_majorant_measurable
    (hg : 4 ≤ g) (hs : WP.Stable g n) (S R : ℝ) :
    let L := chosenAmbientWPLift W₀ g n
    ∀ labels : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L Y).group,
      windowLabelsAgreeAtLift A T AC W₀ L labels hs →
        Measurable (fun Y => fixedWindowPantsDeletionMajorantAtLift A T AC Y S R (L Y) (labels Y)) := by
  dsimp only
  intro labels hLabels
  exact fixed_window_pants_deletion_majorant_measurable_at_classical_lift
    A T AC labels W₀ S₀ hg hs hLabels S R

include S₀ in
/-- The same original deletion budget costs little-o along the sublinear WP
sequence, with the actual uniform labels and all original windows. -/
theorem sublinear_fixed_window_pants_deletion_majorant_isLittleO
    {ι : Type*} {ℓ : Filter ι} (gs ns : ι → ℕ)
    (hg : Tendsto gs ℓ atTop) (hn : Tendsto ns ℓ atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) ℓ (𝓝 0))
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    let L (i : ι) := chosenAmbientWPLift W₀ (gs i) (ns i)
    ∀ labels : ∀ i (Y : G.Moduli (gs i) (ns i) (fun _ => 0)),
        Fin (ns i) ≃ ParabolicCuspClass (L i Y).group,
      (∀ i hs, windowLabelsAgreeAtLift A T AC W₀ (L i) (labels i) hs) →
      let cost (i : ι) := ∫⁻ Y, fixedWindowPantsDeletionMajorantAtLift A T AC Y S R
        (L i Y) (labels i Y) ∂wpProbability G (gs i) (ns i)
      (∀ᶠ i in ℓ, cost i ≠ ⊤) ∧
      (fun i => (cost i).toReal) =o[ℓ] (fun i => (ns i : ℝ) ^ 2 / (gs i : ℝ)) := by
  dsimp only
  intro labels hLabels
  exact sublinear_fixed_window_pants_deletion_majorant_isLittleO_at_classical_lift
    A T AC W₀ S₀ gs ns hg hn hd labels hLabels S R hS hR

end WP.V5.Stage1.FixedEnergy
