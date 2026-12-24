import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SquareFourierLaplacian

/-! The period cell and the precise measured torus of the Fourier basis
give the same `L²` readout and the same Fourier coefficients. -/

noncomputable section
set_option autoImplicit false

open Complex Filter MeasureTheory Set UnitAddTorus

namespace WP.V5.Spectral.SchulzeExact

local instance unitSquareReadoutHaarMeasure : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

abbrev squareTorusMeasure : Measure (UnitAddTorus (Fin 2)) :=
  Measure.pi fun _ : Fin 2 => AddCircle.haarAddCircle (T := 1)

abbrev squareCellMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))

def compactTorusSquareReadout : UnitAddTorus (Fin 2) → ℝ × ℝ :=
  fun t => MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
    ((measurableEquivPiIoc (fun _ : Fin 2 => 0) t).val)

theorem measurePreserving_compactTorusSquareReadout :
    MeasurePreserving compactTorusSquareReadout squareTorusMeasure squareCellMeasure := by
  let a : Fin 2 → ℝ := fun _ => 0
  let s : Set (Fin 2 → ℝ) := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}
  have hs : MeasurableSet s := MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  have h := (measurePreserving_subtype_coe hs).comp (measurePreserving_equivPiIoc a)
  have hPi : (volume : Measure (Fin 2 → ℝ)).restrict s =
      Measure.pi fun _ => volume.restrict (Ioc (0 : ℝ) 1) := by
    have he : s = Set.univ.pi (fun _ => Ioc (0 : ℝ) 1) := by ext x; simp [s,a,Set.mem_pi]
    rw [he,volume_pi,Measure.restrict_pi_pi]
  rw [hPi] at h
  exact (measurePreserving_piFinTwo (fun _ => volume.restrict (Ioc (0 : ℝ) 1))).comp h

theorem compactTorusSquareReadout_mk (x : ℝ × ℝ) (h₁ : x.1 ∈ Ioc (0 : ℝ) 1)
    (h₂ : x.2 ∈ Ioc (0 : ℝ) 1) :
    compactTorusSquareReadout (fun i => (((finTwoArrowEquiv ℝ).symm x i : ℝ) : UnitAddCircle)) =
      x := by
  let w := (finTwoArrowEquiv ℝ).symm x
  have hw (i : Fin 2) : w i ∈ Ioc (0 : ℝ) (0 + 1) := by
    fin_cases i
    · simpa [w] using h₁
    · simpa [w] using h₂
  change (finTwoArrowEquiv ℝ) ((measurableEquivPiIoc (fun _ : Fin 2 => 0)
    (fun i => (w i : UnitAddCircle))).val) = x
  have hRep : (measurableEquivPiIoc (fun _ : Fin 2 => 0)
      (fun i => (w i : UnitAddCircle))).val = w := by
    funext i
    change (AddCircle.equivIoc 1 0 (w i : UnitAddCircle)).val = _
    rw [AddCircle.equivIoc_coe_eq (hw i)]
  rw [hRep,Equiv.apply_symm_apply]

/-- Pulling back from the half-open period cell gives exactly the
normalized Haar representation, including for arbitrary `L²` functions. -/
theorem compact_torus_square_l2_readout (f : ℝ × ℝ → ℂ) (hf : MemLp f 2 squareCellMeasure) :
    ∃ h : MemLp (f ∘ compactTorusSquareReadout) 2 squareTorusMeasure,
      ‖h.toLp (f ∘ compactTorusSquareReadout)‖ = ‖hf.toLp f‖ ∧
      ∀ n, (mFourierBasis (d := Fin 2)).repr (h.toLp (f ∘ compactTorusSquareReadout)) n =
        squareFourierCoeff f n := by
  let p := compactTorusSquareReadout
  have hP := measurePreserving_compactTorusSquareReadout
  have h := hf.comp_measurePreserving hP
  refine ⟨h,?_,?_⟩
  · rw [Lp.norm_toLp,Lp.norm_toLp,eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hP]
  · intro n
    rw [mFourierBasis_repr]
    have hFourier : mFourierCoeff (h.toLp (f ∘ p)) n = mFourierCoeff (f ∘ p) n := by
      unfold mFourierCoeff
      apply integral_congr_ae
      filter_upwards [h.coeFn_toLp] with t ht
      rw [ht]
    rw [hFourier,← squareFourierCoeff_eq_torus]
    unfold squareFourierCoeff
    apply integral_congr_ae
    have hCell : ∀ᵐ x ∂squareCellMeasure, x ∈ (Ioc (0 : ℝ) 1) ×ˢ (Ioc (0 : ℝ) 1) := by
      change ∀ᵐ x ∂((volume.restrict (Ioc (0 : ℝ) 1)).prod (volume.restrict (Ioc (0 : ℝ) 1))), _
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
    filter_upwards [hCell] with x hx
    rw [Function.comp_apply]
    dsimp only [p]
    rw [compactTorusSquareReadout_mk x hx.1 hx.2]

end WP.V5.Spectral.SchulzeExact
