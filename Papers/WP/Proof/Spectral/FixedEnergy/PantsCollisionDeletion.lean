import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionDeletionCut
import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionMultiplicity
import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistMean

/-! Isolation after removing the actual rooted-marked collision budget. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set Filter MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.CoreMarking
open WP.V5.Local.Representation WP.V5.Local.CoreSL
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.Stage1.TrueCutRecording
open WP.V5.PreassignedCut WP.V5.Spectral WP.V5.Stage1.CarrierCount WP.V5.Stage1.OriginalMarkedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups ENNReal Asymptotics Classical BigOperators _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
  (β : ∀ Y : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)

/-- A measurable upper bound for the number of nonisolated original
waists removed after crossing reduction. -/
def pantsCollisionDeletionMajorant (L : ℝ) : ℝ≥0∞ :=
  let M := Nat.ceil (2 * L / Real.pi) + 2
  (M * M.factorial : ℕ) * ∑ t : IntersectingCarrierType M,
    actualFixedTypeMarkedCount A T AC.complete_domain β
      t.val.1.val t.val.2.1.val t.val.2.2.val (4 * L) X

/-- The same collision budget with the source lift and labels displayed. -/
def pantsCollisionDeletionMajorantAtLift
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (labels : Fin n ≃ ParabolicCuspClass l.group) (L : ℝ) : ℝ≥0∞ :=
  let M := Nat.ceil (2 * L / Real.pi) + 2
  (M * M.factorial : ℕ) * ∑ t : IntersectingCarrierType M,
    actualFixedTypeMarkedCountAtLift A T AC.complete_domain
      t.val.1.val t.val.2.1.val t.val.2.2.val (4 * L) X l labels

/-- The finite geometrically bounded catalogue gives a finite pointwise budget. -/
theorem pantsCollisionDeletionMajorant_ne_top (L : ℝ) :
    pantsCollisionDeletionMajorant A T AC X β L ≠ ⊤ := by
  unfold pantsCollisionDeletionMajorant
  apply ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
  apply ENNReal.sum_ne_top.mpr
  intro i _
  unfold actualFixedTypeMarkedCount
  apply ENNReal.sum_ne_top.mpr
  intro r _
  refine ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity)) ?_
  apply ENNReal.sum_ne_top.mpr
  intro o _
  unfold actualOrderedFixedTypeCount
  rw [tsum_fintype]
  apply ENNReal.sum_ne_top.mpr
  intro σ _
  dsimp only
  split_ifs <;> simp

local notation "surfaceX" => A.model g n X
local notation "completeX" => AC.complete_domain g n X
local notation "nativeLift" => chosenSourceLift (BorderedGeometry.surface surfaceX)

/-- Every original leaf whose interior is contained in some marked root
can be removed from the fixed original cut with the displayed budget. The
survivors' neighborhoods will be jointly injective whenever each failure
on a subfamily produces such a root. -/
private theorem remove_leaves_with_native_root {k : ℕ}
    (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (L : ℝ) :
    ∃ s : Finset (Fin k),
      (∀ i ∈ s, ∀ a : IntersectingPantsRootRecord surfaceX completeX (β X) L,
        ¬((Cuts.cut o X κ hκ).piece (leaf i)).point ''
          intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model ⊆
          (piece surfaceX completeX nativeLift (β X) a.window a.vertex).point ''
            intrinsicInterior (piece surfaceX completeX nativeLift (β X) a.window a.vertex).model) ∧
      (k : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) + pantsCollisionDeletionMajorant A T AC X β L := by
  classical
  let M := Nat.ceil (2 * L / Real.pi) + 2
  let R := IntersectingPantsRootRecord surfaceX completeX (β X) L
  let Q (a : R) := piece surfaceX completeX nativeLift (β X) a.window a.vertex
  let C (i : Fin k) := (Cuts.cut o X κ hκ).piece (leaf i)
  let hit (i : Fin k) (a : R) :=
    (C i).point '' intrinsicInterior (C i).model ⊆
      (Q a).point '' intrinsicInterior (Q a).model
  let bad := Finset.univ.filter (fun i => ∃ a, hit i a)
  let kept := Finset.univ \ bad
  have hbad (i : Fin k) : i ∈ bad ↔ ∃ a, hit i a := by simp [bad]
  refine ⟨kept,?_,?_⟩
  · intro i hi a ha
    exact (Finset.mem_sdiff.mp hi).2 ((hbad i).mpr ⟨a,ha⟩)
  let _ : Finite R := intersecting_pants_root_records_finite A T AC X β L
  let _ : Fintype R := Fintype.ofFinite R
  let φ (i : ↥bad) : R := ((hbad i.val).mp i.property).choose
  have hφ (i : ↥bad) : hit i.val (φ i) := ((hbad i.val).mp i.property).choose_spec
  have hFiber (a : R) : Nat.card {i : ↥bad // φ i = a} ≤ M := by
    let s := bad.filter (fun i => hit i a)
    let f (i : {i : ↥bad // φ i = a}) : ↥s := by
      obtain ⟨i,hi⟩ := i
      exact ⟨i.val,Finset.mem_filter.mpr ⟨i.property,by simpa only [hi] using hφ i⟩⟩
    have hf : Function.Injective f := fun i j h =>
      Subtype.ext (Subtype.ext (congrArg (fun w : ↥s => w.val) h))
    have hcard := Nat.card_le_card_of_injective f hf
    have hs : Nat.card ↥s = s.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hs] at hcard
    have hE := actual_pants_leaves_per_collision_carrier_le A T AC Cuts X κ o hκ leaf hleaf
      (Q a) (pieceAt_region surfaceX completeX nativeLift (nativeTuple surfaceX completeX nativeLift a.window)
        (nativeTuple_injective surfaceX completeX nativeLift a.window) (nativeTuple_simple surfaceX completeX nativeLift a.window)
        (nativeTuple_disjoint surfaceX completeX nativeLift a.window) (β X) a.vertex)
      s (fun i hi => (Finset.mem_filter.mp hi).2)
    have hM : (Q a).model.negativeEuler ≤ M := by
      have hh : (Q a).model.negativeEuler ≤ Nat.ceil (2 * L / Real.pi) := by
        exact_mod_cast a.complexity_upper.trans (Nat.le_ceil _)
      omega
    exact hcard.trans (hE.trans hM)
  have hCard := Fintype.card_congr (Equiv.sigmaFiberEquiv φ)
  rw [Fintype.card_sigma, Fintype.card_coe] at hCard
  have hBadCard : bad.card ≤ M * Nat.card R := calc
    _ = ∑ a : R, Fintype.card {i : ↥bad // φ i = a} := hCard.symm
    _ ≤ ∑ _a : R, M := Finset.sum_le_sum (fun a _ => by
      rw [←Nat.card_eq_fintype_card]
      exact hFiber a)
    _ = _ := by simp [Nat.card_eq_fintype_card,mul_comm]
  have hRoots : ((Nat.card R : ℕ) : ℝ≥0∞) ≤ _ :=
    intersecting_pants_root_record_count_le A T AC X β L
  have hK : k = kept.card + bad.card := by
    have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin k)) bad
    simpa [kept] using h.symm
  have hBad' : (bad.card : ℝ≥0∞) ≤ (M : ℝ≥0∞) * (Nat.card R : ℝ≥0∞) := by
    exact_mod_cast hBadCard
  calc
    (k : ℝ≥0∞) = (kept.card : ℝ≥0∞) + (bad.card : ℝ≥0∞) := by exact_mod_cast hK
    _ ≤ (kept.card : ℝ≥0∞) + (M : ℝ≥0∞) * (Nat.card R : ℝ≥0∞) :=
      add_le_add (le_refl _) hBad'
    _ ≤ _ := by
      simpa only [pantsCollisionDeletionMajorant,M,Nat.cast_mul,mul_assoc] using
        add_le_add (le_refl (kept.card : ℝ≥0∞)) (mul_le_mul' (le_refl (M : ℝ≥0∞)) hRoots)

/-- On the actual original cut, deletion of at most the stated marked
budget leaves a jointly embedded set of model neighborhoods. -/
theorem original_pants_isolation_after_collision_deletion
    (R₀ : CofiniteSurfaceGroup) (P₀ : PeripheralSystem R₀.val 3) (pants₀ : ReferencePants R₀ P₀ 0)
    (d S radius : ℝ) (hd : 0 < d) (hR : 0 ≤ radius) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (g n k : ℕ) (o : T.Orbit g n k)
      (X : G.Moduli g n (fun _ => 0)) (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
      (_hB : DeckRegularity (A.model g n X).surface)
      (l : SL2Lift (sourceDeck (A.model g n X).surface)),
    let B := A.model g n X
    let hc := AC.complete_domain g n X
    let _ := source_lift_discrete B.surface l
    let _ := source_lift_free B.surface l
    let F := cutClasses B.surface hc B.curves l (physicalCut A X κ)
    ∀ (β : ∀ Y : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)
      (leaf : Fin k → Fin (T.cut o).components) (_hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
      (_hwaist : ∀ i, H.length (κ i) ∈ Icc d S) (p : Fin k → ℍ) (_hp : ∀ i, p i ∈ cutOpen l.group F)
      (_hY : ∀ i, sourceImage B hc l F (p i) = ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
        intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model),
      Nat.ceil (2 * L / Real.pi) + 3 ≤ g →
      ∃ (j : ℕ) (sel : Fin j → Fin k), Function.Injective sel ∧
        Function.Injective (jointNeighborhoodProjection l.group (fun _ : Fin j => F) (p ∘ sel)
          (fun _ => radius)) ∧ (k : ℝ≥0∞) ≤ (j : ℝ≥0∞) + pantsCollisionDeletionMajorant A T AC X β L := by
  obtain ⟨L,hL,hGeom⟩ := original_pants_collision_native_root A T AC Cuts R₀ P₀ pants₀ d S radius hd hR
  refine ⟨L,hL,?_⟩
  dsimp only
  intro g n k o X κ hκ hB l β leaf hleaf hwaist p hp hY hg
  obtain ⟨s,hNoRoot,hLoss⟩ := remove_leaves_with_native_root A T AC Cuts X β o κ hκ leaf hleaf L
  let e : Fin s.card ≃ ↥s := s.equivFin.symm
  let sel (i : Fin s.card) : Fin k := (e i).val
  have hsel : Function.Injective sel := fun i j h => e.injective (Subtype.ext h)
  refine ⟨s.card,sel,hsel,?_,hLoss⟩
  by_contra hFail
  obtain ⟨i,a,ha⟩ :=
    hGeom g n k o X κ hκ hB l (β X) leaf hleaf hwaist p hp hY s.card sel hsel hg hFail
  exact hNoRoot (sel i) (e i).property a ha

variable {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
  (S₀ : ClassicalBorderedSlices W₀)

include S₀ in
/-- The deletion majorant is measurable on the original WP moduli space. -/
theorem pantsCollisionDeletionMajorant_measurable
    (hg : 3 ≤ g) (hs : WP.Stable g n)
    (hLabels : SourceLabelsAgree A AC.complete_domain β W₀ hs) (L : ℝ) :
    Measurable (fun X => pantsCollisionDeletionMajorant A T AC X β L) := by
  unfold pantsCollisionDeletionMajorant
  apply Measurable.const_mul
  apply Finset.measurable_sum
  intro i _
  exact actual_fixed_type_marked_count_measurable A T AC β W₀ S₀ hs hLabels
    (by intro h; have hh := congrArg Prod.fst h; omega)
    (by intro h; have hh := congrArg Prod.fst h; omega) _ _ _ _

include S₀ in
/-- The explicit marked collision deletion budget has expected size
(o(n^2/g)) on the same normalized WP law, by (S.12). -/
theorem sublinear_pants_collision_deletion_majorant_isLittleO
    {ι : Type*} {l₀ : Filter ι} (gs ns : ι → ℕ)
    (hg : Tendsto gs l₀ atTop) (hn : Tendsto ns l₀ atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) l₀ (𝓝 0))
    (b : ∀ i (Y : G.Moduli (gs i) (ns i) (fun _ => 0)),
      Fin (ns i) ≃ ParabolicCuspClass (chosenSourceLift (A.model (gs i) (ns i) Y).surface).group)
    (hLabels : ∀ i hs, SourceLabelsAgree A AC.complete_domain (b i) W₀ hs)
    (L : ℝ) (hL : 0 ≤ L) :
    (∀ᶠ i in l₀, (∫⁻ Y, pantsCollisionDeletionMajorant A T AC Y (b i) L
      ∂wpProbability G (gs i) (ns i)) ≠ ⊤) ∧
    ((fun i => (∫⁻ Y, pantsCollisionDeletionMajorant A T AC Y (b i) L
      ∂wpProbability G (gs i) (ns i)).toReal) =o[l₀] (fun i => (ns i : ℝ) ^ 2 / (gs i : ℝ))) := by
  let M := Nat.ceil (2 * L / Real.pi) + 2
  exact sublinear_marked_carrier_majorant_isLittleO A T AC W₀ S₀ gs ns hg hn hd b hLabels L hL
    (M * M.factorial) (fun i Y => pantsCollisionDeletionMajorant A T AC Y (b i) L)
    (Eventually.of_forall (fun _ _ => le_rfl))

end WP.V5.Stage1.FixedEnergy
