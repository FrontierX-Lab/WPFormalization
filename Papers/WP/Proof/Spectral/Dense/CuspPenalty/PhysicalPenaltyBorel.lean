import Papers.WP.Proof.Spectral.Dense.CuspPenalty.ActualPhysicalPenaltyInfimum
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Borel readout of the original actual penalized geodesic infimum. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Set MeasureTheory
open scoped BigOperators ENNReal Classical

namespace WP.V5.DenseGeometry
open WP WP.External WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortActualCutRealizationGeometry

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ}

private def penaltyLengthRatio {r : ℕ} (o : T.Orbit g n r)
    (c : Fin (T.cut o).components) (β : ℝ) (ℓ : Fin r → ℝ) : ℝ :=
  ((∑ i, ℓ i) + β*CutGraphData.cuspCount (T.cut o) c) /
    (2*Real.pi*((reducedCutComplexity (T.cut o) c:ℝ)+CutGraphData.cuspCount (T.cut o) c))

/-- Strict sublevels of the original infimum are exact countable unions of
events on the actual orbit sums. The whole-surface competitor is included
and infimum attainment is unnecessary. -/
theorem measurable_markedGeodesicPenaltyInfimum (MI : MirzakhaniIntegration G H T)
    (hs : WP.Stable g n) (β : ℝ) (hβ : 0 ≤ β) :
    Measurable (markedGeodesicPenaltyInfimum T (g:=g) (n:=n) β) := by
  classical
  apply measurable_of_Iio
  intro t
  let Center {r : ℕ} (o : T.Orbit g n r) :=
    {c : Fin (T.cut o).components // 1 ≤ r ∧
      ∀ i : Fin r, ∃! b : Fin 2, (T.cut o).edgeVertex (i,b)=c}
  let test {r : ℕ} (o : T.Orbit g n r) (c : Center o) (ℓ : Fin r → ℝ) : ℝ≥0∞ :=
    if penaltyLengthRatio T o c.val β ℓ < t then 1 else 0
  have hTest {r : ℕ} (o : T.Orbit g n r) (c : Center o) : Measurable (test o c) := by
    apply Measurable.ite _ measurable_const measurable_const
    have hRatio : Continuous (penaltyLengthRatio T o c.val β) := by
      unfold penaltyLengthRatio
      exact ((continuous_finsetSum _ fun i _ => continuous_apply i).add continuous_const).div_const _
    exact measurableSet_Iio.preimage hRatio.measurable
  have hPositive {r : ℕ} (o : T.Orbit g n r) (c : Center o)
      (X : G.Moduli g n (fun _ => 0)) :
      0 < T.orbitSum o (test o c) X ↔
        ∃ f : {f : Fin r → H.Primitive g n X // T.orbitMem o X f},
          penaltyLengthRatio T o c.val β (fun i => H.length (f.val i)) < t := by
    constructor
    · contrapose!
      intro h
      have hz (f : {f : Fin r → H.Primitive g n X // T.orbitMem o X f}) :
          test o c (fun i => H.length (f.val i)) = 0 := ite_eq_right (not_lt.mpr (h f))
      simp only [MulticurveTopology.orbitSum,hz,tsum_zero,le_refl]
    · rintro ⟨f,hf⟩
      have he : test o c (fun i => H.length (f.val i)) = 1 := ite_eq_left hf
      have h := ENNReal.le_tsum (f := fun w : {f : Fin r → H.Primitive g n X // T.orbitMem o X f} =>
        test o c (fun i => H.length (w.val i))) f
      rw [he] at h
      exact zero_lt_one.trans_le h
  have hWhole : 0 ≤ wholeSurfacePenalty g n β := by
    have h : (2:ℝ) < 2*(g:ℝ)+n := by exact_mod_cast hs
    exact div_nonneg (mul_nonneg hβ (Nat.cast_nonneg n))
      (mul_nonneg (by positivity) (by linarith))
  let Whole := {X : G.Moduli g n (fun _ => 0) | wholeSurfacePenalty g n β < t}
  let E {r : ℕ} (o : T.Orbit g n r) (c : Center o) :=
    {X : G.Moduli g n (fun _ => 0) | 0 < T.orbitSum o (test o c) X}
  have hEq : markedGeodesicPenaltyInfimum T β ⁻¹' Iio t =
      Whole ∪ ⋃ (r : ℕ) (o : T.Orbit g n r) (c : Center o), E o c := by
    ext X
    let R := {wholeSurfacePenalty g n β} ∪ Set.range (fun M : MarkedPenaltyCut T X => M.ratio β)
    have hBd : BddBelow R := by
      refine ⟨0,?_⟩
      rintro _ (hm|⟨M,rfl⟩)
      · exact (mem_singleton_iff.mp hm) ▸ hWhole
      · exact div_nonneg (add_nonneg M.perimeter_nonneg (mul_nonneg hβ (Nat.cast_nonneg _))) M.area_pos.le
    have hNonempty : R.Nonempty := ⟨wholeSurfacePenalty g n β,Or.inl rfl⟩
    change sInf R < t ↔ _
    rw [csInf_lt_iff hBd hNonempty]
    simp only [mem_union,mem_iUnion,Whole,E,mem_ofPred_eq]
    constructor
    · rintro ⟨p,hp,hp'⟩
      rcases hp with hp|⟨M,rfl⟩
      · exact Or.inl (mem_singleton_iff.mp hp ▸ hp')
      · let c : Center M.orbit := ⟨M.centre,M.rank_pos,M.centre_side⟩
        exact Or.inr ⟨M.rank,M.orbit,c,(hPositive M.orbit c X).mpr
          ⟨⟨M.geodesics,M.orbit_mem⟩,hp'⟩⟩
    · rintro (ht | ⟨r,o,c,hc⟩)
      · exact ⟨wholeSurfacePenalty g n β,Or.inl rfl,ht⟩
      · obtain ⟨f,hf⟩ := (hPositive o c X).mp hc
        let M : MarkedPenaltyCut T X := ⟨r,c.property.1,o,f.val,f.property,c.val,c.property.2⟩
        exact ⟨M.ratio β,Or.inr ⟨M,rfl⟩,hf⟩
  rw [hEq]
  have hWholeSet : MeasurableSet Whole := by
    change MeasurableSet ((fun _ : G.Moduli g n (fun _ => 0) => wholeSurfacePenalty g n β) ⁻¹' Iio t)
    exact measurableSet_Iio.preimage measurable_const
  refine hWholeSet.union (MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun o =>
    MeasurableSet.iUnion fun c => ?_)
  exact measurableSet_Ioi.preimage (MI.orbitSum_measurable o _ (hTest o c))

/-- In the original physical quotient the same infimum is Borel. This uses
the exact area and boundary formulas, without a spectral comparison. -/
theorem measurable_physicalGeodesicPenaltyInfimum
    (A : AmbientRealization H) {hcomplete : ∀ g n X, (A.model g n X).surface.domain = univ}
    (Cuts : ActualCutRealizationData A T hcomplete) (MI : MirzakhaniIntegration G H T)
    (hs : WP.Stable g n) (β : ℝ) (hβ : 0 ≤ β) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => physicalGeodesicPenaltyInfimum A Cuts X β) := by
  simpa only [physical_geodesic_penalty_infimum_eq] using
    (measurable_markedGeodesicPenaltyInfimum T MI hs β hβ)

end WP.V5.DenseGeometry
