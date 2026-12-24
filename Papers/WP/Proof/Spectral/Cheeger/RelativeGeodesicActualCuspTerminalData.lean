import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualSignedCuspPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicStraighteningArea
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalPlacement

/-! Recover the original cusp terminal trace data in the actual lifted
coordinate, with its signed physical displacement and original parameter. -/

noncomputable section
set_option autoImplicit false
open Filter Function Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.Spectral.RelativeGeodesic

/-- The actual original cusp lifts supply the cusp branch of the genuine
terminal interface, with height tending to infinity and the same
signed unwrapped longitudinal displacement. -/
theorem exists_actual_cusp_terminal_data_of_original_lifts
    (γ P : SL(2, ℝ)) (L : ℝ)
    (hForm : inFrame P γ = unipotent L ∨ inFrame P γ = -unipotent L)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hQDeck : ∀ t, q (t + 1) = γ • q t)
    (w : ℕ → ℝ → ℍ) (hw : ∀ k, ContDiff ℝ ∞ (fun t => (w k t : ℂ)))
    (hWDeck : ∀ k t, w k (t + 1) = γ • w k t)
    (H : ℕ → ℝ) (hH : Tendsto H atTop atTop)
    (hRange : ∀ k, range (w k) ⊆ range (fun s : ℝ => P • ambientCuspUpper 0 (-(H k), s))) :
    ∃ (tr : StraighteningTrace) (terminal : ℕ → LiftedCurve),
      (∀ r s, γ • (P • tr.coordinatePoint r s) =
        P • tr.coordinatePoint r (s + tr.initialCurve.displacement)) ∧
      (∀ t, P • tr.initialPoint t = q t) ∧
      (∀ k, tr.IsTerminalCurve k (terminal k)) ∧
      (∀ k t, P • tr.curvePoint (terminal k) t = w k t) := by
  let d := originalCuspSecantChart P false
  let curve (p : ℝ → ℍ) (hp : ContDiff ℝ ∞ (fun t => (p t : ℂ)))
      (hDeck : ∀ t, p (t + 1) = γ • p t) : LiftedCurve :=
    {
      radial := fun t => (d (p t)).im
      longitudinal := fun t => (d (p t)).re
      radial_smooth := (Complex.imCLM.contDiff.comp
        (originalCuspSecantChart_contDiff_curve P false p hp)).of_le (by simp)
      longitudinal_smooth := by
        have h : ContDiff ℝ ∞ (Complex.reCLM ∘ (⇑d ∘ p)) := Complex.reCLM.contDiff.comp
          (originalCuspSecantChart_contDiff_curve P false p hp)
        exact h.of_le (by simp)
      radial_closed := by
        have he : p 1 = γ • p 0 := by simpa only [zero_add] using hDeck 0
        rw [he, originalCuspSecantChart_deck_add P γ false L hForm]
        simp only [d, Complex.add_im, Complex.ofReal_im, add_zero]
    }
  let initial := curve q hq hQDeck
  let tr := StraighteningTrace.cusp initial H hH
  let terminal (k : ℕ) := curve (w k) (hw k) (hWDeck k)
  have hDisplacement : initial.displacement = L := by
    change (d (q 1)).re - (d (q 0)).re = L
    have he : q 1 = γ • q 0 := by simpa only [zero_add] using hQDeck 0
    rw [he, originalCuspSecantChart_deck_add P γ false L hForm]
    simp only [Complex.add_re, Complex.ofReal_re]
    ring
  have hRound (r s : ℝ) : logHeightPoint r s = ambientCuspUpper 0 (-r, s) := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> simp [logHeightPoint, ambientCuspUpper]
  have hP (r s : ℝ) : d (P • logHeightPoint r s) = ⟨s,r⟩ := by
    rw [hRound, originalCuspSecantChart_point]
    simp
  have hPoint (p : ℝ → ℍ) (hp : ContDiff ℝ ∞ (fun t => (p t : ℂ)))
      (hDeck : ∀ t, p (t + 1) = γ • p t) (t : ℝ) :
      P • tr.curvePoint (curve p hp hDeck) t = p t := by
    change P • logHeightPoint (d (p t)).im (d (p t)).re = p t
    apply d.injective
    rw [hP]
  refine ⟨tr, terminal, ?_, hPoint q hq hQDeck, ?_, fun k => hPoint (w k) (hw k) (hWDeck k)⟩
  · intro r s
    change γ • (P • logHeightPoint r s) = P • logHeightPoint r (s + initial.displacement)
    apply d.injective
    rw [originalCuspSecantChart_deck_add P γ false L hForm, hP, hP, hDisplacement]
    apply Complex.ext <;> simp
  · intro k t _
    change (d (w k t)).im = H k
    obtain ⟨s, hs⟩ := hRange k (mem_range_self t)
    rw [← hs]
    change (d (P • ambientCuspUpper 0 (-(H k), s))).im = _
    rw [← hRound, hP]

end WP.Spectral.RelativeGeodesic
