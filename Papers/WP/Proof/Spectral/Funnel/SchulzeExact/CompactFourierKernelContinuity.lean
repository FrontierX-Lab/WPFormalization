import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.UnitSquareTorusReadout

/-! A kernel supported strictly within the true physical square descends
continuously to the periodic Hilbert chart, including its seam. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set UnitAddTorus
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private abbrev squareTorus := UnitAddTorus (Fin 2)

private abbrev periodOpenSquare : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

private abbrev periodMeasuredSquare : Set (ℝ × ℝ) := Ioc 0 1 ×ˢ Ioc 0 1

private def compactSquareTorusProjection (x : ℝ × ℝ) : squareTorus :=
  fun i => (((finTwoArrowEquiv ℝ).symm x i : ℝ) : UnitAddCircle)

private theorem continuous_compactSquareTorusProjection :
    Continuous compactSquareTorusProjection := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_fst
  · exact (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_snd

private theorem compactTorusSquareReadout_proj (x : squareTorus) :
    compactSquareTorusProjection (compactTorusSquareReadout x) = x := by
  funext i
  have h (j : Fin 2) :
      (((AddCircle.equivIoc (1 : ℝ) 0 (x j)).val : ℝ) : UnitAddCircle) = x j :=
    (AddCircle.equivIoc 1 0).symm_apply_apply (x j)
  fin_cases i
  · exact h 0
  · exact h 1

private theorem compactTorusSquareReadout_mem (x : squareTorus) :
    compactTorusSquareReadout x ∈ periodMeasuredSquare := by
  change (AddCircle.equivIoc (1 : ℝ) 0 (x 0)).val ∈ Ioc 0 1 ∧
    (AddCircle.equivIoc (1 : ℝ) 0 (x 1)).val ∈ Ioc 0 1
  exact ⟨by simpa only [zero_add] using (AddCircle.equivIoc 1 0 (x 0)).property,
    by simpa only [zero_add] using (AddCircle.equivIoc 1 0 (x 1)).property⟩

private theorem continuousAt_compactTorusSquareReadout (x : squareTorus)
    (hx : ∀ i, x i ≠ 0) : ContinuousAt compactTorusSquareReadout x := by
  have h (i : Fin 2) : ContinuousAt
      (fun y : squareTorus => (AddCircle.equivIoc (1 : ℝ) 0 (y i)).val) x := by
    have hVal : ContinuousAt (fun y : squareTorus => y i) x :=
      (continuous_apply i).continuousAt
    have hEq : ContinuousAt (AddCircle.equivIoc (1 : ℝ) 0) (x i) :=
      AddCircle.continuousAt_equivIoc 1 0 (hx i)
    have hMid : ContinuousAt (fun y : squareTorus => AddCircle.equivIoc 1 0 (y i)) x :=
      hEq.comp_of_eq hVal rfl
    exact continuous_subtype_val.continuousAt.comp hMid
  exact (h 0).prodMk (h 1)

private theorem compactSquareTorusProjection_away_seam {x : ℝ × ℝ}
    (hx : x ∈ periodOpenSquare) (i : Fin 2) : compactSquareTorusProjection x i ≠ 0 := by
  have h (v : ℝ) (hv : v ∈ Ioo 0 1) : (v : UnitAddCircle) ≠ 0 := by
    intro he
    exact hv.1.ne' ((AddCircle.coe_eq_zero_iff_of_mem_Ico (p := (1 : ℝ))
      ⟨hv.1.le,hv.2⟩).mp he)
  fin_cases i
  · exact h x.1 hx.1
  · exact h x.2 hx.2

/-- Pullback to the measured Fourier chart is jointly continuous if the
physical profile has compact support away from the identified faces. -/
theorem continuousOn_compact_period_square_pullback {X : Type*} [TopologicalSpace X]
    (U : Set X) (A : Set (ℝ × ℝ)) (hA : IsCompact A) (hAInterior : A ⊆ periodOpenSquare)
    (f : X → (ℝ × ℝ) → ℂ)
    (hf : ContinuousOn (Function.uncurry f) (U ×ˢ periodMeasuredSquare))
    (hZero : ∀ x ∈ U, ∀ z ∉ A, f x z = 0) :
    ContinuousOn (fun p : X × squareTorus => f p.1 (compactTorusSquareReadout p.2))
      (U ×ˢ univ) := by
  intro x hx
  by_cases hSeam : ∀ i, x.2 i ≠ 0
  · let j (y : X × squareTorus) := (y.1,compactTorusSquareReadout y.2)
    have hMap : ContinuousAt j x :=
      continuous_fst.continuousAt.prodMk
        ((continuousAt_compactTorusSquareReadout x.2 hSeam).comp continuous_snd.continuousAt)
    have hMaps : MapsTo j (U ×ˢ univ) (U ×ˢ periodMeasuredSquare) :=
      fun y hy => ⟨hy.1,compactTorusSquareReadout_mem y.2⟩
    have hF := hf (j x) (hMaps hx)
    have hCompose : ContinuousWithinAt (Function.uncurry f ∘ j) (U ×ˢ univ) x :=
      hF.comp hMap.continuousWithinAt hMaps
    exact hCompose
  · let C := compactSquareTorusProjection '' A
    have hC : IsClosed C := (hA.image continuous_compactSquareTorusProjection).isClosed
    have hxC : x.2 ∉ C := by
      rintro ⟨q,hq,he⟩
      apply hSeam
      rw [← he]
      exact compactSquareTorusProjection_away_seam (hAInterior hq)
    have hSnd : ContinuousAt (Prod.snd : X × squareTorus → squareTorus) x :=
      continuous_snd.continuousAt
    have hEventually : ∀ᶠ y in 𝓝[U ×ˢ (univ : Set squareTorus)] x, y.2 ∉ C :=
      (hSnd.eventually (hC.isOpen_compl.mem_nhds hxC)).filter_mono nhdsWithin_le_nhds
    have hEq :
        (fun p : X × squareTorus => f p.1 (compactTorusSquareReadout p.2)) =ᶠ[
          𝓝[U ×ˢ (univ : Set squareTorus)] x] fun _ => (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin,hEventually] with y hy hyC
      exact hZero y.1 hy.1 _ (fun hyA =>
        hyC ⟨compactTorusSquareReadout y.2,hyA,compactTorusSquareReadout_proj y.2⟩)
    exact continuousWithinAt_const.congr_of_eventuallyEq hEq
      (hZero x.1 hx.1 _ (fun hxA =>
        hxC ⟨compactTorusSquareReadout x.2,hxA,compactTorusSquareReadout_proj x.2⟩))

end WP.V5.Spectral.SchulzeExact
