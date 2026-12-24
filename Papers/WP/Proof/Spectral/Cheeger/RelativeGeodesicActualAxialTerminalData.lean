import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualSmoothInteriorGeodesic
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalAssembly

/-! Read the original axial endpoint model from genuine physical
Fermi parallels with the unmodified original time parameter. -/

noncomputable section
set_option autoImplicit false
open Function Filter Set Topology
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

private theorem original_fermi_chart_point_and_deck (γ : SL(2, ℝ))
    (hγ : 2 < |Matrix.trace γ.val|) (x : ℍ) :
    let P := conjugator γ hγ
    let d := originalFermiSecantChart P
    P • fermiPoint (d x).im (d x).re = x ∧
      d (γ • x) = d x + (translationLength γ : ℂ) := by
  let P := conjugator γ hγ
  let d := originalFermiSecantChart P
  have hPoint : P • fermiPoint (d x).im (d x).re = x := by
    apply d.injective
    rw [originalFermiSecantChart_point]
  refine ⟨hPoint,?_⟩
  change d (γ • x) = _
  conv_lhs => rw [← hPoint,fermiPoint_deck_angular_step γ hγ (d x).im (d x).re]
  rw [originalFermiSecantChart_point]
  apply Complex.ext <;> simp [d,P]

/-- The phase and radius of the whole original written lift produce its
axial straightening data. Terminal parallels are read at the original
parameters, and their true deck displacement is retained. -/
theorem exists_actual_axial_terminal_data_of_original_lifts
    (γ : SL(2, ℝ)) (hγ : 2 < |Matrix.trace γ.val|)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun t => (q t : ℂ)))
    (hQDeck : ∀ t, q (t+1) = γ • q t)
    (w : ℕ → ℝ → ℍ) (hw : ∀ k, ContDiff ℝ ∞ (fun t => (w k t : ℂ)))
    (hWDeck : ∀ k t, w k (t+1) = γ • w k t)
    (R : ℕ → ℝ) (hR : Tendsto R atTop (𝓝 0))
    (hRange : ∀ k, range (w k) ⊆ range (fun s : ℝ => conjugator γ hγ • fermiPoint (R k) s)) :
    let P := conjugator γ hγ
    ∃ (tr : StraighteningTrace) (terminal : ℕ → LiftedCurve),
      (∀ r s, γ • (P • tr.coordinatePoint r s) =
        P • tr.coordinatePoint r (s+tr.initialCurve.displacement)) ∧
      (∀ t, P • tr.initialPoint t = q t) ∧
      (∀ k, tr.IsTerminalCurve k (terminal k)) ∧
      (∀ k t, P • tr.curvePoint (terminal k) t = w k t) := by
  let P := conjugator γ hγ
  let d := originalFermiSecantChart P
  let ell := translationLength γ
  have hEll : ell ≠ 0 := (translationLength_pos γ hγ).ne'
  let curve (p : ℝ → ℍ) (hp : ContDiff ℝ ∞ (fun t => (p t : ℂ)))
      (hDeck : ∀ t, p (t+1) = γ • p t) : LiftedCurve :=
    {
      radial := fun t => (d (p t)).im
      longitudinal := fun t => (d (p t)).re / ell
      radial_smooth := (Complex.imCLM.contDiff.comp (originalFermiSecantChart_contDiff_curve P p hp)).of_le (by simp)
      longitudinal_smooth := ((Complex.reCLM.contDiff.comp
        (originalFermiSecantChart_contDiff_curve P p hp)).div_const ell).of_le (by simp)
      radial_closed := by
        have he : p 1 = γ • p 0 := by simpa only [zero_add] using hDeck 0
        rw [he,(original_fermi_chart_point_and_deck γ hγ (p 0)).2]
        simp [d,P]
    }
  let c := curve q hq hQDeck
  let tr : StraighteningTrace := .axial c ell R hR
  let terminal (k : ℕ) := curve (w k) (hw k) (hWDeck k)
  have hDisplacement : c.displacement = 1 := by
    change (d (q 1)).re / ell - (d (q 0)).re / ell = 1
    have he : q 1 = γ • q 0 := by simpa only [zero_add] using hQDeck 0
    rw [he,(original_fermi_chart_point_and_deck γ hγ (q 0)).2]
    simp only [Complex.add_re,Complex.ofReal_re]
    field_simp [hEll]
    change (d (q 0)).re + ell - (d (q 0)).re = ell
    ring
  have hPoint (p : ℝ → ℍ) (hp : ContDiff ℝ ∞ (fun t => (p t : ℂ)))
      (hDeck : ∀ t, p (t+1) = γ • p t) (t : ℝ) :
      P • tr.curvePoint (curve p hp hDeck) t = p t := by
    change P • fermiPoint (d (p t)).im (ell * ((d (p t)).re / ell)) = p t
    rw [mul_div_cancel₀ _ hEll]
    exact (original_fermi_chart_point_and_deck γ hγ (p t)).1
  refine ⟨tr,terminal,?_,hPoint q hq hQDeck,?_,fun k => hPoint (w k) (hw k) (hWDeck k)⟩
  · intro r s
    change γ • (P • fermiPoint r (ell*s)) =
      P • fermiPoint r (ell * (s+c.displacement))
    rw [hDisplacement,mul_add,mul_one,fermiPoint_deck_angular_step γ hγ]
  · intro k t _
    change (d (w k t)).im = R k
    obtain ⟨s,hs⟩ := hRange k (mem_range_self t)
    rw [← hs,originalFermiSecantChart_point]

end WP.Spectral.RelativeGeodesic
