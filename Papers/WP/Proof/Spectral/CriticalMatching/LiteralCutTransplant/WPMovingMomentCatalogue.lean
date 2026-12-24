import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingRetainedPhysicalEstimates
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalCatalogueLimit
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeMarkedWindowRate

/-! The common original retained catalogue for the gap moments in K.5. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory Asymptotics WP.Probability WP.RandomGeometry WP.External
open WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Spectral WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof
open WP.V5.Spectral.HeckeTailMomentProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.GoodPantsLowerCount WP.V5.Critical.DisjointPants
open scoped UpperHalfPlane ENNReal NNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u, v, w, z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B : SourceBundle A AC.complete_domain} (W : ClassicalWPSource B) (n : ℕ → ℕ)

/-- Use the one original competitiveness cutoff at deficit c² for every
physical threshold of the moment integral. -/
def originalMomentCatalogue (g : ℕ) (X : G.Moduli g (n g) (fun _ => 0)) :
    Finset (H.Primitive g (n g) X) :=
  if hg : 1 ≤ g then
    if hs : WP.Stable g (n g) then
      let c := cuspScale g (n g)
      let S := edgeWaistCutoff 1 c
      originalMovingGoodBin AC Cuts hg X S (sourceLift W g (n g) hs X)
        (edgeGoodRadius g c) (Icc 0 S)
    else ∅
  else ∅

private theorem modelDeficit_ge_iff_waist_le (t : ℝ) (ht : 0 < t) (htq : t < 1 / 4)
    {g n : ℕ} {X : G.Moduli g n (fun _ => 0)} (γ : H.Primitive g n X) :
    t ≤ 1/4-modelEnergy (H.length γ) ↔ H.length γ ≤ edgeWaistCutoff t 1 := by
  rw [le_sub_comm]
  have ht' : t*(1 : ℝ)^2 < 1/4 := by simpa only [one_pow,mul_one] using htq
  simpa only [one_pow,mul_one] using moving_edge_model_energy_iff_cutoff t 1 ht one_pos ht'
    (H.length γ) (H.length_pos γ).le

private theorem actualMomentCatalogue_filter {g : ℕ} (hg : 1 ≤ g) (hs : WP.Stable g (n g))
    (X : G.Moduli g (n g) (fun _ => 0)) (t : ℝ) (ht : 0 < t) (htq : t < 1 / 4) :
    ((originalMomentCatalogue AC Cuts W n g X).filter
      (fun γ => t ≤ 1/4-modelEnergy (H.length γ))) =
      let c := cuspScale g (n g)
      originalMovingGoodBin AC Cuts hg X (edgeWaistCutoff 1 c) (sourceLift W g (n g) hs X)
        (edgeGoodRadius g c) (Icc 0 (edgeWaistCutoff t 1)) := by
  classical
  ext γ
  simp only [originalMomentCatalogue,dite_eq_left hg,dite_eq_left hs,Finset.mem_filter,
    mem_originalMovingGoodBin,Set.mem_Icc,modelDeficit_ge_iff_waist_le t ht htq]
  refine ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,fun h => ?_⟩
  have hL := ((H.mem_shortPlanar X 2 _ γ).mp h.2.choose).1
  exact ⟨⟨⟨h.1.1,hL⟩,h.2⟩,h.1.2⟩

set_option maxHeartbeats 0 in
-- The original marked window and the physical waist are identified on the same cut.
theorem original_moment_catalogue_windows
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop) :
    OriginalRetainedWindowCatalogue T n (originalMomentCatalogue AC Cuts W n) := by
  unfold OriginalRetainedWindowCatalogue
  have hp := (original_moving_log_waist_regime n hc hclog).1
  filter_upwards [hp,eventually_ge_atTop (2:ℕ)] with g hp hg
  classical
  have hg₁ : 1 ≤ g := by omega
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  let c := cuspScale g (n g)
  let S := edgeWaistCutoff 1 c
  let R := edgeGoodRadius g c
  have hR : 0 ≤ R := by unfold R edgeGoodRadius edgeRadius edgeTransition; positivity
  intro t ht
  have htp : 0 < t := (sq_pos_of_pos hp).trans_le ht.1
  let b := edgeWaistCutoff t 1
  have hM (X : G.Moduli g (n g) (fun _ => 0)) :=
    actualMomentCatalogue_filter AC Cuts W n hg₁ hs X t htp ht.2
  refine ⟨?_,?_⟩
  · simp only [retainedPantsPhysicalCount,hM]
    exact measurable_originalMovingGoodBin_card AC Cuts hs hg₁ B (sourceLift W g (n g) hs)
      S R (Icc 0 b) measurableSet_Icc
  · intro X
    dsimp only
    rw [hM X]
    let l := sourceLift W g (n g) hs X
    constructor
    · intro γ hγ
      have h := (mem_originalMovingGoodBin AC Cuts hg₁ X S l R (Icc 0 b) γ).mp hγ
      exact ((H.mem_shortPlanar X 2 S γ).mp h.2.choose).2
    · intro γ hγ δ hδ hne
      obtain ⟨_,mγ,gγ⟩ := (mem_originalMovingGoodBin AC Cuts hg₁ X S l R (Icc 0 b) γ).mp hγ
      obtain ⟨_,mδ,gδ⟩ := (mem_originalMovingGoodBin AC Cuts hg₁ X S l R (Icc 0 b) δ).mp hδ
      exact originalMovingPantsGood_disjoint AC Cuts hg₁ X S l R hR ⟨γ,mγ⟩ ⟨δ,mδ⟩ gγ hne

set_option maxHeartbeats 0 in
-- The cap geometry uses dependent labels and the original retained region.
/-- Every included original cutoff waist has its literal pants side
and embedded exterior radius on the same marked complete WP sample. -/
theorem original_moment_catalogue_geometry
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => cuspScale g (n g) * Real.log g) atTop atTop) :
    OriginalRetainedPantsGeometry T AC Cuts W n (originalMomentCatalogue AC Cuts W n) := by
  unfold OriginalRetainedPantsGeometry
  have hp := (original_moving_log_waist_regime n hc hclog).1
  have hSmall : ∀ᶠ g in atTop, 1*(cuspScale g (n g))^2 < 1/4 := by
    have h := hc.pow 2
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
    simpa only [one_mul] using h.eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  filter_upwards [hp,hSmall,eventually_ge_atTop (2:ℕ)] with g hp hSmall hg
  intro hs X γ hγ
  have hg₁ : 1 ≤ g := by omega
  let c := cuspScale g (n g)
  let S := edgeWaistCutoff 1 c
  let R := edgeGoodRadius g c
  let l := sourceLift W g (n g) hs X
  rw [originalMomentCatalogue,dite_eq_left hg₁,dite_eq_left hs] at hγ
  obtain ⟨hL,mγ,gγ⟩ := (mem_originalMovingGoodBin AC Cuts hg₁ X S l R (Icc 0 S) γ).mp hγ
  have hE := (moving_edge_model_energy_iff_cutoff 1 c one_pos hp hSmall
    (H.length γ) (H.length_pos γ).le).mpr hL.2
  have hDef : c^2 ≤ 1/4-modelEnergy (H.length γ) := by linarith
  obtain ⟨_,U,hU,hC⟩ := (H.mem_shortPlanar X 2 S γ).mp mγ
  let κ (_ : Fin 1) := γ
  obtain ⟨o,ho,_⟩ := T.orbit_partition X κ (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => H.planar_simple γ U hU) (fun i j h => False.elim (h (Subsingleton.elim i j)))
  obtain ⟨v,hV,_⟩ := planar_two_cusp_leaf_labels (T.cut o) (T.cut_stable o) 0 U
    ((T.planarSide_iff o X κ ho hg₁ 0 U).mp hU) hC
  refine ⟨hDef,o,ho,v,hV,?_⟩
  dsimp only
  intro z hz hImage
  have hhLeaf (i : Fin 1) : PantsLeafData (T.cut o) i v :=
    (Subsingleton.elim (0 : Fin 1) i) ▸ hV
  obtain ⟨hEmbed,hSep⟩ := originalMovingGood_isolation_of_actual_cut AC Cuts hg₁
    X S l R o κ ho (fun _ => v) hhLeaf (fun _ => mγ) (fun _ => gγ)
  have hJ := joint_original_neighborhood_of_physical_isolation T AC Cuts o X κ ho l
    (fun _ => v) hhLeaf (fun _ => z) R (fun _ => hz) (fun _ => hImage) hEmbed hSep
  exact ((joint_projection_injective_iff l.group _ _ _).mp hJ).1 0

private theorem moving_one_window_smaller_cutoff {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (s S : ℝ) (hsS : s ≤ S) :
    windowCount T X S (fun _ : Fin 1 => Icc 0 s) = H.pantsCount X s := by
  classical
  let R := {γ : OrderedTuple T (r:=1) X S // ∀ i, H.length (γ.val.val i) ∈ Icc 0 s}
  let e : R ≃ H.OrderedPlanarTuple X 2 s 1 := {
    toFun γ := ⟨γ.val.val.val, γ.val.val.property.1, fun i =>
      (H.mem_shortPlanar X 2 s _).mpr ⟨(γ.property i).2,
        ((H.mem_shortPlanar X 2 S _).mp (γ.val.val.property.2 i)).2⟩⟩
    invFun γ := ⟨⟨⟨γ.val, γ.property.1, fun i =>
      (H.mem_shortPlanar X 2 S _).mpr
        ⟨((H.mem_shortPlanar X 2 s _).mp (γ.property.2 i)).1.trans hsS,
          ((H.mem_shortPlanar X 2 s _).mp (γ.property.2 i)).2⟩⟩,
        fun i j hij => False.elim (hij (Subsingleton.elim i j))⟩,
      fun i => ⟨(H.length_pos _).le, ((H.mem_shortPlanar X 2 s _).mp (γ.property.2 i)).1⟩⟩
    left_inv _ := Subtype.ext (Subtype.ext (Subtype.ext rfl))
    right_inv _ := Subtype.ext rfl }
  change Nat.card R = H.pantsCount X s
  rw [Nat.card_congr e,H.orderedPantsTuple_card,Nat.descFactorial_one]

theorem edge_waist_cutoff_physical_le
    {c t : ℝ} (hc : 0 < c) (ht : c ^ 2 ≤ t) (htq : t < 1 / 4) :
    edgeWaistCutoff t 1 ≤ edgeWaistCutoff 1 c := by
  have htp : 0 < t := (sq_pos_of_pos hc).trans_le ht
  have hs : 0 < edgeWaistCutoff t 1 :=
    (actual_waist_threshold_exact t 1 htp one_pos (by simpa using htq)).1
  have hE := (moving_edge_model_energy_iff_cutoff t 1 htp one_pos (by simpa using htq)
    (edgeWaistCutoff t 1) hs.le).mpr le_rfl
  apply (moving_edge_model_energy_iff_cutoff 1 c one_pos hc
    (by simpa only [one_mul] using ht.trans_lt htq) _ hs.le).mp
  simp only [one_mul,one_pow,mul_one] at hE ⊢
  linarith

variable (RG : MulticurveRestrictionGeometry G H T)

set_option maxHeartbeats 0 in
-- The count comparison keeps the original window and the threshold loss.
include RG in
/-- The rejected count of the original common moment catalogue admits the
same exact marked witness on every narrower physical threshold. -/
theorem original_moment_catalogue_threshold_loss_le
    {g : ℕ} (hg : 2 ≤ g) (hs : WP.Stable g (n g)) (X : G.Moduli g (n g) (fun _ => 0))
    (hc : 0 < cuspScale g (n g))
    (t : ℝ) (ht : t ∈ Ico ((cuspScale g (n g)) ^ 2) (1 / 4 : ℝ)) :
    let c := cuspScale g (n g)
    let S := edgeWaistCutoff 1 c
    let R := edgeGoodRadius g c
    (((pantsEnergyCount H X (1/4-t) -
      retainedPantsPhysicalCount H (originalMomentCatalogue AC Cuts W n g X) t : ℕ) : ℝ≥0∞)) ≤
      movingMarkedWitnessCount T
        (fun _ _ o => Nonempty (WP.V5.Stage1.TrueCutExpectation.NumericBadRoot (T.cut o) 1))
        (fun _ : Fin 1 => Icc 0 (edgeWaistCutoff t 1)) (4*(S+(2*R+1))) X := by
  classical
  dsimp only
  let c := cuspScale g (n g)
  let S := edgeWaistCutoff 1 c
  let R := edgeGoodRadius g c
  let s := edgeWaistCutoff t 1
  let I (_ : Fin 1) := Icc 0 s
  have hg₁ : 1 ≤ g := by omega
  let l := sourceLift W g (n g) hs X
  have ht₀ : 0 < t := (sq_pos_of_pos hc).trans_le ht.1
  have hS : 0 ≤ S := (actual_waist_threshold_exact 1 c one_pos hc
    (by simpa only [one_mul] using ht.1.trans_lt ht.2)).1.le
  have hR : 0 ≤ R := by unfold R edgeGoodRadius edgeRadius edgeTransition; positivity
  have hsS : s ≤ S := edge_waist_cutoff_physical_le hc ht.1 ht.2
  let α : Fin 1 → ℕ := fun _ => 1
  have hDis : Pairwise (fun i j : Fin 1 => Disjoint (I i) (I j)) :=
    fun i j hij => (hij (Subsingleton.elim i j)).elim
  let D := originalMovingGoodBin AC Cuts hg₁ X S l R (I 0)
  have hD : retainedPantsPhysicalCount H (originalMomentCatalogue AC Cuts W n g X) t = D.card := by
    rw [retainedPantsPhysicalCount,actualMomentCatalogue_filter AC Cuts W n hg₁ hs X t ht₀ ht.2]
  have hFull := moving_one_window_smaller_cutoff (T := T) X s S hsS
  have hFull' := moving_one_window_smaller_cutoff (T := T) X s s le_rfl
  have htOne : t*(1:ℝ)^2<1/4 := by simpa only [one_pow,mul_one] using ht.2
  have hModel := moving_edge_one_window_eq_model_count T X ht₀ one_pos htOne
  have hCount : windowCount T X S I = pantsEnergyCount H X (1/4-t) := by
    rw [hFull,←hFull']
    simpa only [one_pow,mul_one] using hModel
  have hCard := moving_edge_original_good_mixed_loss_eq_rejected_tuple_card AC Cuts hg₁ X
    l S R hR I hDis α
  simp only [Fin.prod_univ_one,α,Nat.descFactorial_one] at hCard
  have hSameSlots {r : ℕ} (hr : r = 1) :
      windowCount T (r:=r) X S (fun _ => Icc 0 s) - D.card =
        Nat.card {p : {p : OrderedTuple T (r:=r) X S // ∀ j,H.length (p.val.val j) ∈ Icc 0 s} //
          ¬ ∀ j,p.val.val.val j ∈ D} := by
    cases hr
    exact hCard
  rw [hD,←hCount,hSameSlots rfl]
  exact moving_edge_original_rejected_tuple_count_le AC Cuts RG X S R l hg hS hR I

end WP.V5.Stage1.LiteralCutTransplant
