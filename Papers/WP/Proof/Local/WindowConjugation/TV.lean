import Papers.WP.Proof.Local.WindowConjugation.Decoder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
namespace WP.V5.Local.WindowConjugation
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup WP.V5.Local.WindowProjective WP.V5.Local.SurfaceRooting

theorem measurable_fixed_reframe (h : PSL2) : Measurable (fun Γ : SurfaceGroup => reframedSurface Γ h) :=
  measurable_reframedSurface.comp (measurable_id.prodMk measurable_const)

theorem conjugated_window_law_from_larger_window (ρ : Measure SurfaceGroup) (h : PSL2)
    (M N : ℕ) (hMN : (N : ℝ)+2*displacement h ≤ (M : ℝ)) :
    (ρ.map (fun Γ => actualFullWindow Γ M)).map (conjugatedFullDecoder h N)=
      (ρ.map (fun Γ => reframedSurface Γ h)).map (fun Γ => actualFullWindow Γ N) := by
  calc
    _=ρ.map (conjugatedFullDecoder h N ∘ fun Γ => actualFullWindow Γ M) :=
      Measure.map_map (measurable_conjugatedFullDecoder h N) (measurable_actual_full_window M)
    _=ρ.map ((fun Γ => actualFullWindow Γ N) ∘ fun Γ => reframedSurface Γ h) := by
      congr 1
      funext Γ
      exact conjugatedFullDecoder_actual Γ h M N hMN
    _=_ := (Measure.map_map (measurable_actual_full_window N) (measurable_fixed_reframe h)).symm

/-- Original event-TV contraction, retaining the whole conjugated group and
all finite-window atoms rather than only a primitive catalogue. -/
theorem conjugated_window_tv_le (ρ σ : Measure SurfaceGroup)
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (h : PSL2) (M N : ℕ)
    (hMN : (N : ℝ)+2*displacement h ≤ (M : ℝ)) :
    totalVariationDistance
      ((ρ.map (fun Γ => reframedSurface Γ h)).map (fun Γ => actualFullWindow Γ N))
      ((σ.map (fun Γ => reframedSurface Γ h)).map (fun Γ => actualFullWindow Γ N)) ≤
      totalVariationDistance (ρ.map (fun Γ => actualFullWindow Γ M))
        (σ.map (fun Γ => actualFullWindow Γ M)) := by
  rw [←conjugated_window_law_from_larger_window ρ h M N hMN,
    ←conjugated_window_law_from_larger_window σ h M N hMN]
  exact event_tv_map_le _ _ _ (measurable_conjugatedFullDecoder h N)
end WP.V5.Local.WindowConjugation
