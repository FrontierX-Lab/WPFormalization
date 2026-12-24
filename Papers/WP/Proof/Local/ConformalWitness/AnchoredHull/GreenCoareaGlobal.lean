import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenCoareaCover

/-! Countable-chart coarea on the actual noncritical part of a native Green field. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Function Manifold

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

/-- Physical coarea and level-integral measurability on every Borel piece of
the actual noncritical domain. The singular pole is outside the domain. -/
theorem actual_green_coarea_on_noncritical
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (U : Set (OrbitSurface Γ)) (hU : IsOpen U) (o : OrbitSurface Γ)
    (u : OrbitSurface Γ → ℝ) (hCont : ContinuousOn u (U \ {o}))
    (hHarmonic : ∀ z : ℍ, OrbitSurface.projection Γ z ∈ U \ {o} →
      HarmonicAt (realComplexLift Γ u) (z : ℂ))
    (B : Set (OrbitSurface Γ)) (hB : MeasurableSet B)
    (G : OrbitSurface Γ → ℝ≥0∞) (hG : Measurable G) :
    let w := greenGradientNorm Γ U o u hHarmonic
    let R := {q ∈ U \ {o} | 0 < w q}
    let F (t : ℝ) := ∫⁻ q in (B ∩ R) ∩ {q | u q = t}, G q ∂Measure.hausdorffMeasure 1
    Measurable F ∧ (∫⁻ q in B ∩ R, ENNReal.ofReal (w q) * G q ∂OrbitSurface.area Γ) = ∫⁻ t, F t := by
  classical
  let O := U \ {o}
  let w := greenGradientNorm Γ U o u hHarmonic
  let R := {q ∈ O | 0 < w q}
  let C := B ∩ R
  let H := (Measure.hausdorffMeasure 1 : Measure (OrbitSurface Γ))
  let F (t : ℝ) := ∫⁻ q in C ∩ {q | u q = t}, G q ∂H
  change Measurable F ∧
    (∫⁻ q in C, ENNReal.ofReal (w q) * G q ∂OrbitSurface.area Γ) = ∫⁻ t, F t
  by_cases hRne : R.Nonempty
  · let _ : Nonempty R := hRne.to_subtype
    have hO : IsOpen O := hU.sdiff isClosed_singleton
    have hR : IsOpen R :=
      (greenGradientNorm_continuousOn Γ U o u hHarmonic hU).isOpen_inter_preimage hO isOpen_Ioi
    have hCM : MeasurableSet C := hB.inter hR.measurableSet
    have hEach (q : R) := actual_green_regular_chart_exists Γ U hU o u hHarmonic q
      q.property.1 q.property.2
    choose e W hW hWt hFirst hInv hFwd hPos hDomain hInj hImage hMem using hEach
    let f (q : R) (p : ℝ × ℝ) := OrbitSurface.projection Γ (UpperHalfPlane.ofComplex ((e q).symm p))
    let V (q : R) := f q '' W q
    obtain ⟨k, hCov⟩ := (HereditarilyLindelofSpace.isLindelof R).indexed_countable_subcover V hImage
      (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩, hMem ⟨x,hx⟩⟩)
    let E (n : ℕ) := disjointed (fun n => C ∩ V (k n)) n
    have hES (n : ℕ) : E n ⊆ C ∩ V (k n) := disjointed_subset _ _
    have hEM (n : ℕ) : MeasurableSet (E n) :=
      MeasurableSet.disjointed (fun n => hCM.inter (hImage (k n)).measurableSet) n
    have hED : Pairwise (Disjoint on E) := disjoint_disjointed _
    have hEU : (⋃ n, E n) = C := by
      change (⋃ n, disjointed (fun n => C ∩ V (k n)) n) = C
      rw [iUnion_disjointed, ← inter_iUnion]
      exact inter_eq_left.mpr (inter_subset_right.trans hCov)
    let u' := O.piecewise u (fun _ => 0)
    have hu' : Measurable u' := hCont.measurable_piecewise continuous_const.continuousOn hO.measurableSet
    have hELevel (n : ℕ) (t : ℝ) : MeasurableSet (E n ∩ {q | u q = t}) := by
      have hEq : E n ∩ {q | u q = t} = E n ∩ u' ⁻¹' {t} := by
        ext q
        constructor
        · rintro ⟨hq, ht⟩
          have ho' : q ∈ O := (hES n hq).1.2.1
          exact ⟨hq, by simpa [u',ho'] using ht⟩
        · rintro ⟨hq, ht⟩
          have ho' : q ∈ O := (hES n hq).1.2.1
          exact ⟨hq, by simpa [u',ho'] using ht⟩
      rw [hEq]
      exact (hEM n).inter (hu' (measurableSet_singleton _))
    let Fₙ (n : ℕ) (t : ℝ) := ∫⁻ q in E n ∩ {q | u q = t}, G q ∂H
    have hEachCoarea (n : ℕ) : Measurable (Fₙ n) ∧
        (∫⁻ q in E n, ENNReal.ofReal (w q) * G q ∂OrbitSurface.area Γ) = ∫⁻ t, Fₙ n t := by
      let j := k n
      let f' := (W j).piecewise (f j) (fun _ => OrbitSurface.projection Γ UpperHalfPlane.I)
      have hF : ContinuousOn (f j) (W j) := fun p hp =>
        ((OrbitSurface.continuous_projection Γ).continuousAt.comp
          ((UpperHalfPlane.contMDiffAt_ofComplex (n := (1 : ℕ)) (hPos j p hp)).continuousAt.comp
            ((hInv j).contDiffAt ((hW j).mem_nhds hp)).continuousAt)).continuousWithinAt
      have hFM : Measurable f' := hF.measurable_piecewise continuous_const.continuousOn (hW j).measurableSet
      let S := f' ⁻¹' E n ∩ W j
      have hS : MeasurableSet S := (hFM (hEM n)).inter (hW j).measurableSet
      have hImageE : f j '' S = E n := by
        ext q
        constructor
        · rintro ⟨p, hp, rfl⟩
          have hPre : f' p ∈ E n := hp.1
          simpa [f', hp.2] using hPre
        · intro hq
          obtain ⟨p,hp,rfl⟩ := (hES n hq).2
          have hp' : p ∈ W j := hp
          change f j p ∈ E n at hq
          exact ⟨p, ⟨by simpa [f',hp'] using hq, hp'⟩, rfl⟩
      have h := actual_green_coarea_local_chart Γ U hU o u hHarmonic (e j) (hFirst j) (W j)
        (hW j) (hWt j) (hInv j) (hFwd j) (hPos j) (hDomain j) (hInj j)
        S hS inter_subset_right G hG
      change Measurable (fun t : ℝ => ∫⁻ q in (f j '' S) ∩ {q | u q = t}, G q ∂H) ∧
        (∫⁻ q in f j '' S, ENNReal.ofReal (w q) * G q ∂OrbitSurface.area Γ) =
          ∫⁻ t : ℝ, ∫⁻ q in (f j '' S) ∩ {q | u q = t}, G q ∂H at h
      rw [hImageE] at h
      exact h
    have hFF : F = fun t => ∑' n, Fₙ n t := by
      funext t
      have hDisj : Pairwise (Disjoint on fun n => E n ∩ {q | u q = t}) := fun i j hij =>
        (hED hij).mono inter_subset_left inter_subset_left
      change (∫⁻ q in C ∩ {q | u q = t}, G q ∂H) = _
      rw [← hEU, iUnion_inter, lintegral_iUnion (fun n => hELevel n t) hDisj]
    have hM : ∀ n, Measurable (Fₙ n) := fun n => (hEachCoarea n).1
    refine ⟨hFF ▸ Measurable.tsum hM, ?_⟩
    rw [hFF, lintegral_tsum (fun n => (hM n).aemeasurable), ← hEU,
      lintegral_iUnion hEM hED]
    exact tsum_congr (fun n => (hEachCoarea n).2)
  · have hR : R = ∅ := Set.not_nonempty_iff_eq_empty.mp hRne
    simp [F, C, hR]

end WP.V5.Local.ConformalWitness.AnchoredHull
