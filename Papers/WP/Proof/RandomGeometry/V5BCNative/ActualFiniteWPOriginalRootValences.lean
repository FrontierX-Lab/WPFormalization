import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPOriginalLiftArea
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinThreeSiteClassification
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanDegeneration
import Papers.WP.Proof.RandomGeometry.V5BCNative.CyclicCuts.GlobalCubic

/-! The strict original finite development has exact cubic and retained
period valences at its distinguished origin, proved from its own atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Brownian.BC.Geometry
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot CyclicReroot

set_option maxHeartbeats 1300000 in
-- The native atlas centers, deck action and finite genus-zero area determine all valences.
/-- No original strict tree loses a cubic or gains a retained orbit at
its own distinguished origin. -/
theorem actual_finite_wp_origin_fan_exact_valences (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves) :
    let i := Fin.last (t.val.1.numLeaves + 1)
    (∀ e : ActualOriginPositiveCenter R.cusps i, actualOriginPositiveFaceValence R.cusps i e = 3) ∧
      ∀ j : {j : Fin (t.val.1.numLeaves + 2) // j ≠ i},
        actualOriginRetainedPeriodValence R.cusps i j = 1 := by
  intro i
  classical
  let S := R.cusps
  let Γ := S.lift.group
  let P := S.atlas.scaling (S.labels i)
  let π := OrbitSurface.projection Γ
  let C := ActualOriginPositiveCenter S i
  let J := {j : Fin (t.val.1.numLeaves + 2) // j ≠ i}
  let _ : Finite C := (actual_labelled_three_nearest_quotient_finite S i).to_subtype
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype J := Fintype.ofFinite J
  let v := actualCubicVertex t.val
  let ab := cubicAngles t.val.1 t.val.2
  have hA (c : CubicIndex t.val.1) : vertexAngles (.inl t.val) (v c) = some (ab c) :=
    actual_vertexAngles_cubic t.val c
  have hCenter (c : CubicIndex t.val.1) :
      ∃ y : ℍ, y.re = (Real.sin (ab c).1 / Real.sin ((ab c).1 + (ab c).2)) * Real.cos (ab c).2 ∧
        y.im = (Real.sin (ab c).1 / Real.sin ((ab c).1 + (ab c).2)) * Real.sin (ab c).2 := by
    obtain ⟨y,h,hr,hi,_⟩ :=
      actual_finite_cubic_exactly_three_site_poles t R hN (v c) (ab c) (hA c) 1
    exact ⟨y,hr,hi⟩
  choose y hyR hyI using hCenter
  let z (c : CubicIndex t.val.1) := finiteOriginKleinChart t R (v c) • y c
  let M (g : Γ) := P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ))
  have hThree (c : CubicIndex t.val.1) : ActualOriginThreeNearest Γ P (z c) := by
    have hZ : z c = (((1 : Γ) : SL(2, ℝ)) * finiteOriginKleinChart t R (v c)) • y c := by
      simp [z]
    obtain ⟨h,g,hh,hg,hAll,hEq⟩ := (actual_origin_cubic_center_iff_three_nearest_sites t R hN
      (z c)).mp ⟨(v c,1),ab c,y c,hA c,hyR c,hyI c,hZ⟩
    change Function.Injective (fun j => originKleinPole (M (g j))) at hg
    have hNearest (j : Fin 3) : ActualOriginNearest Γ P (z c) (g j) := by
      intro e
      change 1 / (M (g j) • z c).im ≤ 1 / (M e • z c).im
      have he : 1 / (M (g j) • z c).im = h := hEq j
      exact he.le.trans (hAll e)
    exact ⟨g 0,g 1,g 2,hNearest 0,hNearest 1,hNearest 2,
      fun h => (by decide : (0 : Fin 3) ≠ 1) (hg h),
      fun h => (by decide : (0 : Fin 3) ≠ 2) (hg h),
      fun h => (by decide : (1 : Fin 3) ≠ 2) (hg h)⟩
  let E (c : CubicIndex t.val.1) : C := ⟨π (z c),z c,hThree c,rfl⟩
  have hE : Function.Injective E := by
    intro e f he
    have hProj : π (z e) = π (z f) := congrArg Subtype.val he
    obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hProj
    change (d : SL(2, ℝ)) • z e = z f at hd
    have hd' : ((d : SL(2, ℝ)) * finiteOriginKleinChart t R (v e)) • y e =
        (((1 : Γ) : SL(2, ℝ)) * finiteOriginKleinChart t R (v f)) • y f := by
      simpa only [z,mul_smul,Subgroup.coe_one,one_smul] using hd
    have hIndex := actual_origin_cubic_center_recovers_atlas_index t R hN (v e,d) (v f,1)
      (ab e) (ab f) (hA e) (hA f) (y e) (y f) (hyR e) (hyI e) (hyR f) (hyI f) hd'
    exact Sum.inl_injective ((vertexPartitionEquiv t.val.1).injective
      ((vertexIndexEquiv t.val).injective (congrArg Prod.fst hIndex)))
  have hC : t.val.1.numNodes ≤ Fintype.card C := by
    have h := Nat.card_le_card_of_injective E hE
    rw [cubicIndex_card,Nat.card_eq_fintype_card] at h
    exact h
  have hJ := Nat.card_congr (Equiv.optionSubtypeNe i)
  rw [Finite.card_option,Nat.card_fin] at hJ
  have hJ' : Fintype.card J + 1 = t.val.1.numLeaves + 2 := by
    change Nat.card J + 1 = _ at hJ
    rw [Nat.card_eq_fintype_card] at hJ
    exact hJ
  let d (e : C) := actualOriginPositiveFaceValence S i e - 2
  let m := actualOriginRetainedPeriodValence S i
  have hd (e : C) : 1 ≤ d e := by
    have h := actual_origin_positive_face_valence_ge_three S i e
    dsimp only [d]
    omega
  have hm (j : J) : 1 ≤ m j := actual_origin_retained_period_valence_ge_one S i j
  have hdSum : Fintype.card C ≤ ∑ e, d e := by
    rw [←show (∑ _ : C, (1 : ℕ)) = Fintype.card C by simp]
    exact Finset.sum_le_sum (fun e _ => hd e)
  have hmSum : Fintype.card J ≤ ∑ j, m j := by
    rw [←show (∑ _ : J, (1 : ℕ)) = Fintype.card J by simp]
    exact Finset.sum_le_sum (fun j _ => hm j)
  obtain ⟨hf,hArea⟩ := actual_finite_wp_labelled_lift_cofinite t.val R
  have hTotal := actual_origin_quotient_fan_genus_zero_card S i (by omega) hf hArea
  rw [actual_origin_quotient_fan_card_of_valences S i] at hTotal
  change (∑ e, d e) + (∑ j, m j) = 2 * (t.val.1.numLeaves + 2) - 4 at hTotal
  have hLeaf : t.val.1.numLeaves = t.val.1.numNodes + 1 := by
    generalize t.val.1 = s
    induction s with
    | nil => rfl
    | node a l r hl hr => simp only [BinaryTree.numLeaves,BinaryTree.numNodes,hl,hr]; omega
  have hds : (∑ e, d e) = Fintype.card C := by omega
  have hms : (∑ j, m j) = Fintype.card J := by omega
  have hOne {T : Type} [Fintype T] (D : T → ℕ)
      (hLo : ∀ e, 1 ≤ D e) (hSum : (∑ e, D e) = Fintype.card T) (e : T) : D e = 1 := by
    by_contra hne
    have hLt : 1 < D e := Nat.lt_of_le_of_ne (hLo e) (fun he => hne he.symm)
    have hStrict : (∑ _ : T, (1 : ℕ)) < ∑ e, D e :=
      Finset.sum_lt_sum (fun e _ => hLo e) ⟨e,Finset.mem_univ e,hLt⟩
    simp [hSum] at hStrict
  refine ⟨fun e => ?_,fun j => hOne m hm hms j⟩
  have h := hOne d hd hds e
  change actualOriginPositiveFaceValence S i e = 3
  dsimp only [d] at h
  omega

end WP.V5.Brownian.BC.FiniteForestGeometry
