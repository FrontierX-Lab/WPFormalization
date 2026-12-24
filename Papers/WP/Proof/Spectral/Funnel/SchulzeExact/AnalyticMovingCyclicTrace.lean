import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MovingRectangularTraceRows
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ContinuousWeakHolomorphic
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.SeparatedEndPoleTrace

/-! The trace of the actual two measured cyclic factors uses the
continuous adjoint row norms and the weak original band coefficients. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped Topology ComplexConjugate

namespace WP.V5.Spectral.SchulzeExact

private abbrev Domain := {z : ℂ | 1 / 2 < z.re}

set_option maxHeartbeats 1550000 in
-- The trace uses the same original analytic adjoint at the conjugate parameter.
/-- A common measured band between two holomorphic physical factors
has its analytic and jointly continuous exact contracted trace. -/
theorem exists_analytic_moving_cyclic_trace
    {T E H I : Type*} [TopologicalSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (b : HilbertBasis I ℂ H) (K L : T → ℂ → E →L[ℂ] H)
    (hK : ∀ t, AnalyticOnNhd ℂ (K t) {z : ℂ | 1 / 2 < z.re})
    (hL : ∀ t, AnalyticOnNhd ℂ (L t) {z : ℂ | 1 / 2 < z.re})
    (u v : T × Domain → lp (fun _ : I => E) 2) (hu : Continuous u) (hv : Continuous v)
    (hU : ∀ p i, u p i = (K p.1 p.2.val).adjoint (b i))
    (hV : ∀ p i, v p i = (L p.1 (conj p.2.val)).adjoint (b i))
    (M : T → ℂ → E →L[ℂ] E)
    (hM : ∀ t, AnalyticOnNhd ℂ (M t) {z : ℂ | 1 / 2 < z.re})
    (hWeak : ∀ a b : E, Continuous (fun p : T × Domain => inner ℂ a (M p.1 p.2.val b)))
    (hLocal : ∀ z₀ ∈ {z : ℂ | 1 / 2 < z.re}, ∃ O : Set ℂ, IsOpen O ∧ z₀ ∈ O ∧
      O ⊆ {z : ℂ | 1 / 2 < z.re} ∧ ∃ C ≥ (0 : ℝ), ∀ t, ∀ z ∈ O, ‖M t z‖ ≤ C) :
    ∃ C : T → ℂ → ℂ,
      (∀ t, AnalyticOnNhd ℂ (C t) {z : ℂ | 1 / 2 < z.re}) ∧
      ContinuousOn (fun p : T × ℂ => C p.1 p.2) {p | 1 / 2 < p.2.re} ∧
      ∀ p : T × Domain, C p.1 p.2.val = contractedRowsTrace (M p.1 p.2.val) (u p) (v p) := by
  classical
  let D := {z : ℂ | 1 / 2 < z.re}
  have hD : IsOpen D := isOpen_lt continuous_const Complex.continuous_re
  have hConj : MapsTo conj D D := by
    intro z hz
    change 1 / 2 < (conj z).re
    have hh : 1 / 2 < z.re := hz
    simpa only [Complex.conj_re] using hh
  let U (t : T) (z : ℂ) : lp (fun _ : I => E) 2 := if h : z ∈ D then u (t,⟨z,h⟩) else 0
  let V (t : T) (z : ℂ) : lp (fun _ : I => E) 2 := if h : z ∈ D then v (t,⟨z,h⟩) else 0
  have hUV (t : T) (z : ℂ) (hz : z ∈ D) :
      U t z = u (t,⟨z,hz⟩) ∧ V t z = v (t,⟨z,hz⟩) :=
    ⟨dite_eq_left hz,dite_eq_left hz⟩
  let C (t : T) (z : ℂ) := contractedRowsTrace (M t z) (U t z) (V t z)
  have hRead (p : T × Domain) :
      C p.1 p.2.val = contractedRowsTrace (M p.1 p.2.val) (u p) (v p) := by
    dsimp only [C]
    rw [(hUV _ _ p.2.property).1,(hUV _ _ p.2.property).2]
  have hC : Continuous (fun p : T × Domain => C p.1 p.2.val) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨O,hO,hO₀,hOD,R,hR,hBound⟩ := hLocal p.2.val p.2.property
    let N : Set (T × Domain) := {q | q.2.val ∈ O}
    have hN : IsOpen N := hO.preimage (continuous_subtype_val.comp continuous_snd)
    apply (continuousOn_iff_continuous_domRestrict.mpr _).continuousAt (hN.mem_nhds hO₀)
    have h := continuous_contracted_rows_trace
      (fun q : N => M q.val.1 q.val.2.val) (fun q : N => u q.val) (fun q : N => v q.val)
      (hu.comp continuous_subtype_val) (hv.comp continuous_subtype_val) R hR
      (fun q => hBound q.val.1 q.val.2.val q.property)
      (fun a b => (hWeak a b).comp continuous_subtype_val)
    exact h.congr fun q => (hRead q.val).symm
  have hCC : ContinuousOn (fun p : T × ℂ => C p.1 p.2) {p | 1 / 2 < p.2.re} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    let S := {p : T × ℂ | 1 / 2 < p.2.re}
    let f (p : S) : T × Domain := (p.val.1,⟨p.val.2,p.property⟩)
    have hf : Continuous f := (continuous_fst.comp continuous_subtype_val).prodMk
      (Continuous.subtype_mk (continuous_snd.comp continuous_subtype_val) (fun p : S => p.property))
    exact hC.comp hf
  refine ⟨C,?_,hCC,hRead⟩
  intro t
  have hUC : ContinuousOn (U t) D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hu.comp (continuous_const.prodMk continuous_id)).congr
      (fun z : D => (hUV t z.val z.property).1.symm)
  have hVC : ContinuousOn (V t) D := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hv.comp (continuous_const.prodMk continuous_id)).congr
      (fun z : D => (hUV t z.val z.property).2.symm)
  apply analytic_contracted_rows_trace D hD (M t) (U t) (V t) hUC hVC
  · intro Z hZ hZD
    obtain ⟨R,hR⟩ := hZ.exists_bound_of_continuousOn ((hM t).continuousOn.mono hZD)
    exact ⟨max 0 R,le_max_left _ _,fun z hz => (hR z hz).trans (le_max_right _ _)⟩
  · intro i
    apply DifferentiableOn.analyticOnNhd _ hD
    have hLAdj := analyticOnNhd_conjugated_adjoint D hD hConj (L t) (hL t)
    have hScalar : DifferentiableOn ℂ (fun z =>
        inner ℂ (b i) (K t z (M t z ((L t (conj z)).adjoint (b i))))) D := by
      intro z hz
      have hR := (hLAdj z hz).differentiableAt.clm_apply (differentiableAt_const (b i))
      have hM' := ((hM t) z hz).differentiableAt.clm_apply hR
      have hK' := ((hK t) z hz).differentiableAt.clm_apply hM'
      exact ((innerSL ℂ (b i)).differentiableAt.comp z hK').differentiableWithinAt
    apply hScalar.congr
    intro z hz
    rw [(hUV t z hz).1,(hUV t z hz).2,hU (t,⟨z,hz⟩) i,hV (t,⟨z,hz⟩) i]
    exact (K t z).adjoint_inner_left _ _

/-- At the fixed original negative anchor, the moving pole subtraction
has exactly the signed two-point trace readout, with the observed mode
mass of the same original quotient. -/
theorem exists_analytic_relative_cyclic_trace_of_matched_pole
    {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] [LocallyCompactSpace T]
    (p : T → Domain) (hp : Continuous p) (w : Domain)
    (hw : ∀ t, w ≠ p t) (A B : T → ℂ → ℂ) (m : T → ℂ)
    (hA : ∀ t, AnalyticOnNhd ℂ (A t) {z : ℂ | 1 / 2 < z.re})
    (hB : ∀ t, AnalyticOnNhd ℂ (B t) {z : ℂ | 1 / 2 < z.re})
    (hAC : ContinuousOn (fun a : T × ℂ => A a.1 a.2) {a | 1 / 2 < a.2.re})
    (hBC : ContinuousOn (fun a : T × ℂ => B a.1 a.2) {a | 1 / 2 < a.2.re})
    (hMass : ∀ t, B t (p t).val = m t) :
    ∃ W : T → ℂ → ℂ,
      (∀ t, AnalyticOnNhd ℂ (W t) {z : ℂ | 1 / 2 < z.re}) ∧
      Continuous (fun a : T × Domain => W a.1 a.2.val) ∧
      ∀ (t : T) (z : Domain), z ≠ p t →
        let δ (v : Domain) := (p t).val * (1 - (p t).val) - v.val * (1 - v.val)
        W t z.val =
          (A t z.val + (δ z)⁻¹ * B t z.val) -
            (A t w.val + (δ w)⁻¹ * B t w.val) -
            m t * ((δ z)⁻¹ - (δ w)⁻¹) := by
  let A' (t : T) (z : ℂ) := -A t z
  let B' (t : T) (z : ℂ) := -B t z
  obtain ⟨E,hEA,hEC,hRead⟩ := exists_reduced_separated_end_trace p hp A' B'
    (fun t => (hA t).neg) (fun t => (hB t).neg) hAC.neg hBC.neg
  let W (t : T) (z : ℂ) := E t z - E t w.val
  have hBase : Continuous (fun t : T => E t w.val) := hEC.comp
    (continuous_id.prodMk continuous_const)
  refine ⟨W,fun t z hz => (hEA t z hz).sub analyticAt_const,
    hEC.sub (hBase.comp continuous_fst),?_⟩
  intro t z hz
  dsimp only [W]
  rw [hRead t z hz,hRead t w (hw t)]
  simp only [A',B',hMass,neg_neg,div_eq_mul_inv]
  ring

end WP.V5.Spectral.SchulzeExact
