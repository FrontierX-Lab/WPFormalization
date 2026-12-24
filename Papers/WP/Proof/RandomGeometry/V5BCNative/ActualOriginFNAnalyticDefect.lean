import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginAnalyticDefectNull
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginWPDefectTransfer
import Papers.WP.Proof.Local.TwoRootLeadingWeighted.Measure

/-! The real analytic zero-set argument uses the literal positive FN coordinate measure. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory Filter Topology
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.Joint WP.V5.Stage1.TwoRootWeighted
open WP.External WP.External.HyperbolicPacking

namespace WP.V5.Brownian.BC

private theorem split_real_coord_analytic (m : ℕ) (x : Fin (m + m) → ℝ) :
    AnalyticAt ℝ (splitReal m m : (Fin (m + m) → ℝ) → (Fin m → ℝ) × (Fin m → ℝ)) x := by
  have hEval (i : Fin (m + m)) : AnalyticAt ℝ (fun z : Fin (m + m) → ℝ => z i) x := by
    have he : (fun z : Fin (m + m) → ℝ => z i) =
        (ContinuousLinearMap.proj (R := ℝ) i : (Fin (m + m) → ℝ) → ℝ) := by
      funext z
      rfl
    rw [he]
    exact (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x
  have hFun : (splitReal m m : (Fin (m + m) → ℝ) → (Fin m → ℝ) × (Fin m → ℝ)) =
      fun y => (fun i => y (Fin.castAdd m i),fun i => y (Fin.natAdd m i)) :=
    funext (splitReal_apply m m)
  rw [hFun]
  exact (AnalyticAt.pi fun i => hEval (Fin.castAdd m i)).prod
    (AnalyticAt.pi fun i => hEval (Fin.natAdd m i))

set_option maxHeartbeats 2100000 in
-- The finite reindexing transports both the actual positive-length inequalities and Lebesgue measure.
/-- A nonzero real analytic defect in the literal positive length and twist chart has
null zero set for the original FN coordinate measure. -/
theorem actual_positive_fn_analytic_defect_ae_ne_zero (g n : ℕ)
    (f : FNCoordinateSpace g n → ℝ) (hf : AnalyticOnNhd ℝ f (fnPositiveCone g n))
    (hNonzero : ∃ x ∈ fnPositiveCone g n, f x ≠ 0) :
    ∀ᵐ x ∂positiveCoordinateMeasure g n, f x.val ≠ 0 := by
  let m := pantsDimension g n
  let L := splitReal m m
  let D := fnPositiveCone g n
  let J : Fin (m + m) → Set ℝ := Fin.addCases (fun _ => Ioi 0) (fun _ => univ)
  have hJOpen (i : Fin (m + m)) : IsOpen (J i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [J,Fin.addCases_left] using (isOpen_Ioi : IsOpen (Ioi (0 : ℝ)))
    · simpa only [J,Fin.addCases_right] using (isOpen_univ : IsOpen (univ : Set ℝ))
  have hJConn (i : Fin (m + m)) : IsPreconnected (J i) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [J,Fin.addCases_left] using (convex_Ioi (0 : ℝ)).isPreconnected
    · simpa only [J,Fin.addCases_right] using (isPreconnected_univ : IsPreconnected (univ : Set ℝ))
  have hD : L ⁻¹' D = Set.pi univ J := by
    ext x
    change (∀ i : Fin m, 0 < (L x).1 i) ↔ (∀ i ∈ univ, x i ∈ J i)
    rw [show L x = _ from splitReal_apply m m x]
    constructor
    · intro h i _
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [J,Fin.addCases_left,mem_Ioi] using (h j)
      · simp only [J,Fin.addCases_right,mem_univ]
    · intro h i
      have hi := h (Fin.castAdd m i) (mem_univ _)
      simpa only [J,Fin.addCases_left,mem_Ioi] using hi
  have hAna : AnalyticOnNhd ℝ (fun x => f (L x)) (Set.pi univ J) := by
    intro x hx
    have hX : L x ∈ D := by rw [←hD] at hx; exact hx
    have ha := (hf (L x) hX).comp (f := L) (split_real_coord_analytic m x)
    rw [show (fun y => f (L y)) = f ∘ L from by funext y; rfl]
    exact ha
  obtain ⟨x,hx,hX⟩ := hNonzero
  have hLx : L (L.symm x) = x := L.apply_symm_apply x
  have hxD : L.symm x ∈ Set.pi univ J := by
    rw [←hD]
    change L (L.symm x) ∈ D
    rwa [hLx]
  have hBox := real_analytic_box_ae_ne_zero (m + m) J hJOpen hJConn _ hAna
    ⟨L.symm x,hxD,by simpa only [hLx] using hX⟩
  have hV : (volume : Measure (Fin (m + m) → ℝ)).restrict (L ⁻¹' D) =
      Measure.pi (fun i => (volume : Measure ℝ).restrict (J i)) := by
    rw [hD,volume_pi,Measure.restrict_pi_pi]
  have hMap : ((volume : Measure (Fin (m + m) → ℝ)).restrict (L ⁻¹' D)).map L =
      (volume : Measure (FNCoordinateSpace g n)).restrict D := by
    rw [←Measure.restrict_map L.measurable (fnPositiveCone_open g n).measurableSet]
    rw [(splitReal_measurePreserving m m).map_eq]
  have hMeas : MeasurableSet {x : FNCoordinateSpace g n | x ∈ D ∧ f x ≠ 0} := by
    apply IsOpen.measurableSet
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem ((fnPositiveCone_open g n).mem_nhds hy.1)
      ((hf y hy.1).continuousAt (isOpen_ne.mem_nhds hy.2))
  have hMapped : ∀ᵐ x ∂(volume : Measure (FNCoordinateSpace g n)).restrict D,
      x ∈ D ∧ f x ≠ 0 := by
    rw [←hMap]
    apply (ae_map_iff L.measurable.aemeasurable hMeas).mpr
    rw [hV]
    filter_upwards [hBox] with y hy
    rw [←hD] at hy
    exact hy
  rw [←positiveCoordinateMeasure_map g n] at hMapped
  exact (ae_of_ae_map measurable_subtype_coe.aemeasurable hMapped).mono fun _ hy => hy.2

universe u v w
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ppsi}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hcomplete : CompleteAmbient A}
  {B : SourceBundle A hcomplete} {g n : ℕ} {hs : WP.Stable g n}

/-- Countable exact analytic defects with individual nonzero witnesses can be removed in
the original coordinates before descent to the original WP quotient. -/
theorem actual_wp_ae_of_nonzero_analytic_fn_defects (S : ClassicalWPTypeSource B g n hs)
    {I : Type*} [Countable I] (defect : I → FNCoordinateSpace g n → ℝ)
    (hAnalytic : ∀ i, AnalyticOnNhd ℝ (defect i) (fnPositiveCone g n))
    (hNonzero : ∀ i, ∃ x ∈ fnPositiveCone g n, defect i x ≠ 0)
    (p : G.Moduli g n (fun _ => 0) → Prop) (hp : MeasurableSet {X | p X})
    (hOriginal : ∀ x : PositiveFNDomain g n, (∀ i, defect i x.val ≠ 0) →
      p (S.q (S.fn.chart.symm x))) :
    ∀ᵐ X ∂G.wpMeasure g n (fun _ => 0), p X := by
  apply actual_wp_ae_of_countable_marked_defect_complement S
    (fun i (x : PositiveFNDomain g n) => defect i x.val) p hp _ hOriginal
  intro i
  have h := actual_positive_fn_analytic_defect_ae_ne_zero g n (defect i) (hAnalytic i) (hNonzero i)
  simpa only [ae_iff,not_ne_iff] using h

end WP.V5.Brownian.BC
