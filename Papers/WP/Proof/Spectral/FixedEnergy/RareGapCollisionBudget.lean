import Papers.WP.Proof.Spectral.FixedEnergy.RareGapFixedTrial
import Papers.WP.Proof.Spectral.FixedEnergy.PantsCollisionDeletion
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeTailMoments
import Papers.WP.Proof.Geometry.CoherentSL.SourceWithLift

/-! The fixed-window collision budget gives a literal embedded single
pants trial whenever there is a bounded-waist model candidate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open WP WP.External WP.RandomGeometry WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.CoreSL
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortIntrinsicCompletionGeometry
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.Geometry.HyperbolicCusps
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly WP.V5.Spectral.HeckeScalarProof WP.V5.Spectral.HeckeProfileProof
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.GoodPantsLowerCount
open WP.V5.Critical.DisjointPants WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open Set MeasureTheory Filter Real
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

theorem fixed_deficit_count_eq_waist_count {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) (b : ℝ) (hb : 0 < b) (hbq : b < 1/4) :
    pantsEnergyCount H X (1/4-b) = H.pantsCount X (edgeWaistCutoff b 1) := by
  apply pantsEnergyCount_eq_prefix
  intro s hs
  have hb' : b*(1:ℝ)^2 < 1/4 := by simpa only [one_pow,mul_one] using hbq
  have h := Set.ext_iff.mp (moving_edge_model_superlevel_Icc b 1 hb one_pos hb') s
  change (0 ≤ s ∧ b ≤ waistProfile s/(1:ℝ)^2) ↔ 0 ≤ s ∧ s ≤ edgeWaistCutoff b 1 at h
  simp only [hs,true_and,one_pow,div_one] at h
  rw [modelEnergy_eq_quarter_sub_waistProfile]
  exact (by constructor <;> intro hh <;> linarith only [hh] :
    1/4-waistProfile s ≤ 1/4-b ↔ b≤waistProfile s).trans h

/-- The exact original collar collision budget is sufficient for the
fixed rare event; no probability-level hypothesis is used. -/
theorem wp_fixed_rare_gap_when_collision_budget_lt_one
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered)
    (T : MulticurveTopology.{u,v,w,z} G H) (AC : AmbientCurveCompatibility A.ambient T)
    (Cuts : ActualCutRealizationData A.ambient T AC.complete_domain)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (β : ∀ g (Y : G.Moduli g (n g) (fun _=>0)),
      Fin (n g) ≃ ParabolicCuspClass (chosenAmbientWPLift W g (n g) Y).group)
    (t b d : ℝ) (ht : 0 < t) (htb : t < b) (hb : b < 1/4) (hd : 0 < d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ g in atTop, ∀ (X : G.Moduli g (n g) (fun _=>0)),
      0 < pantsEnergyCount H X (1/4-b) → H.pantsCount X d = 0 →
      pantsCollisionDeletionMajorantAtLift A.ambient T AC X
        (chosenAmbientWPLift W g (n g) X) (β g X) L < 1 →
      t ≤ 1/4-sourceActualGap W hG g (n g) X := by
  obtain ⟨R,hR,hTrial⟩ := wp_fixed_rare_gap_of_original_pants T AC Cuts D.slices A.bordered D.native
    FF hs03 hG Q n hn t b ht htb hb
  let S := edgeWaistCutoff b 1
  let ref := W.typeData 0 3 hs03
  obtain ⟨L,hL,hIso⟩ := original_pants_isolation_after_collision_deletion A.ambient T AC Cuts
    ref.reference ref.referencePeripheral ref.pants d S R hd hR.le
  refine ⟨L,hL,?_⟩
  filter_upwards [hTrial,eventually_ge_atTop (Nat.ceil (2*L/Real.pi)+3)] with g hTrial hg
  intro X hN hNoShort hLow
  have hg₁ : 1 ≤ g := by omega
  have hs : WP.Stable g (n g) := by unfold WP.Stable; omega
  rw [fixed_deficit_count_eq_waist_count X b (ht.trans htb) hb] at hN
  change 0 < H.planarCount X 2 S at hN
  rw [H.planarCount_eq_card] at hN
  obtain ⟨γ,hγ⟩ := Finset.card_pos.mp hN
  obtain ⟨hLen,U,hU,hUcard⟩ := (H.mem_shortPlanar X 2 S γ).mp hγ
  let κ (_ : Fin 1) := γ
  obtain ⟨o,ho,_⟩ := T.orbit_partition X κ (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => H.planar_simple _ _ hU) (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))
  obtain ⟨j,hj,_⟩ := planar_two_cusp_leaf_labels (T.cut o) (T.cut_stable o) 0 U
    ((T.planarSide_iff o X κ ho hg₁ 0 U).mp hU) hUcard
  have hlo : d ≤ H.length γ := by
    by_contra! h
    have hm : γ ∈ H.shortPlanar X 2 d := (H.mem_shortPlanar X 2 d γ).mpr ⟨h.le,U,hU,hUcard⟩
    change H.planarCount X 2 d = 0 at hNoShort
    rw [H.planarCount_eq_card] at hNoShort
    exact (not_lt_of_ge (Nat.le_of_eq hNoShort)) (Finset.card_pos.mpr ⟨γ,hm⟩)
  have hDef : b ≤ 1/4-modelEnergy (H.length γ) := by
    have hb' : b*(1:ℝ)^2 < 1/4 := by simpa only [one_pow,mul_one] using hb
    rw [modelEnergy_eq_quarter_sub_waistProfile]
    have hi := Set.ext_iff.mp (moving_edge_model_superlevel_Icc b 1 (ht.trans htb) one_pos hb') (H.length γ)
    exact by
      have h := (hi.mpr ⟨(H.length_pos γ).le,hLen⟩).2
      simp only [one_pow,div_one] at h
      linarith only [h]
  apply hTrial hs X γ o ho j hj hDef
  intro p hp hP
  let l := sourceLift W g (n g) hs X
  let Z : Fin 1 → ℍ := fun _ => p
  obtain ⟨m,sel,hSel,hEmbed,hLoss⟩ := hIso g (n g) 1 o X κ ho (B.regularity g (n g) hs X) l
    (β g) (fun _ => j) (fun i => Subsingleton.elim i 0 ▸ hj) (fun _ => ⟨hlo,hLen⟩)
    Z (fun _ => hp) (fun _ => hP) hg
  have hm : 0 < m := by
    by_contra! hn
    have he : m = 0 := by omega
    simp only [he,Nat.cast_one,Nat.cast_zero,zero_add] at hLoss
    exact (not_le_of_gt hLow) hLoss
  let i : Fin m := ⟨0,hm⟩
  exact ((joint_projection_injective_iff _ _ _ _).mp hEmbed).1 i

end WP.V5.Stage1.FixedEnergy
