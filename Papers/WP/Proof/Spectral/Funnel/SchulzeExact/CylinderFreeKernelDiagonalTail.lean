import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderDiagonalTail
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelBound

/-! The actual scalar nonidentity cylinder correction for the explicit
free hyperbolic kernel, including its zero-waist endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

private def cylinderWeightedDiagonalTail (A : ℝ) (W : ℝ≥0 → ℝ → ℝ) (p : ℝ≥0 × ℂ) : ℂ :=
  ∫ a in Ioi A, (W p.1 a : ℂ) * ∑' n : {n : ℤ // n ≠ 0},
    freeHyperbolicResolventKernel p.2 (pinchingCylinderDiagonalDisplacement p.1 a n.val)

private def closedRealPartBand (r R : ℝ) : Set (ℝ≥0 × ℂ) :=
  {q | r ≤ q.2.re ∧ q.2.re ≤ R}

private theorem free_kernel_weighted_tail_continuousOn_band (A r R : ℝ) (hA : 0 < A)
    (hr : 1 / 2 < r) (W : ℝ≥0 → ℝ → ℝ) (hW : Continuous (uncurry W))
    (hB : ∀ ell a, ‖W ell a‖ ≤ 1) :
    ContinuousOn (cylinderWeightedDiagonalTail A W) (closedRealPartBand r R) := by
  let B := closedRealPartBand r R
  let X := {z : ℂ // r ≤ z.re ∧ z.re ≤ R}
  let K (z : X) (t : ℝ) := freeHyperbolicResolventKernel z.val t
  let j (q : X × ℝ) : ℂ × ℝ := (q.1.val,q.2)
  have hJ₁ : Continuous (fun q : X × ℝ => q.1.val) := continuous_subtype_val.comp continuous_fst
  have hJ : Continuous j := hJ₁.prodMk continuous_snd
  have hKMap : MapsTo j (Set.univ ×ˢ Ioi (0 : ℝ)) {q | 0 < q.1.re ∧ 0 < q.2} := by
    intro q hq
    exact ⟨lt_of_lt_of_le (by linarith) q.1.property.1,hq.2⟩
  let D : Set (X × ℝ) := Set.univ ×ˢ Ioi (0 : ℝ)
  let E : Set (ℂ × ℝ) := {q | 0 < q.1.re ∧ 0 < q.2}
  let F (q : ℂ × ℝ) := freeHyperbolicResolventKernel q.1 q.2
  have hF : ContinuousOn F E := free_hyperbolic_resolvent_kernel_continuousOn
  have hJOn : ContinuousOn j D := hJ.continuousOn
  have hKComp : ContinuousOn (F ∘ j) D := hF.comp hJOn hKMap
  have hK : ContinuousOn (uncurry K) D := hKComp
  obtain ⟨C,hC,hPow⟩ := free_hyperbolic_resolvent_kernel_power_bound r R (A ^ 2)
    (by linarith) (sq_pos_of_pos hA)
  have hTail := pinching_cylinder_diagonal_weighted_tail_continuous K hK A C r hA hC hr
    (fun z t ht => hPow _ _ z.property.1 z.property.2 ht) W hW hB
  let e (q : B) : ℝ≥0 × X := (q.val.1,⟨q.val.2,q.property⟩)
  have hE₁ : Continuous (fun q : B => q.val.1) := continuous_fst.comp continuous_subtype_val
  have hE₂ : Continuous (fun q : B => (⟨q.val.2,q.property⟩ : X)) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have hE : Continuous e := hE₁.prodMk hE₂
  apply continuousOn_iff_continuous_domRestrict.mpr
  change Continuous (fun q : B => cylinderWeightedDiagonalTail A W q.val)
  simpa only [cylinderWeightedDiagonalTail,e,K,Function.comp_def] using hTail.comp hE

/-- The fixed physical end integral of the explicit free resolvent
kernel's nonidentity diagonal part is jointly continuous for Re z > 1/2. -/
theorem free_hyperbolic_cylinder_diagonal_weighted_tail_continuousOn
    (A : ℝ) (hA : 0 < A) (W : ℝ≥0 → ℝ → ℝ) (hW : Continuous (uncurry W))
    (hWBound : ∀ ell a, ‖W ell a‖ ≤ 1) :
    ContinuousOn (fun p : ℝ≥0 × ℂ => ∫ a in Ioi A, (W p.1 a : ℂ) * ∑' n : {n : ℤ // n ≠ 0},
      freeHyperbolicResolventKernel p.2 (pinchingCylinderDiagonalDisplacement p.1 a n.val))
      {p | (1 / 2 : ℝ) < p.2.re} := by
  change ContinuousOn (cylinderWeightedDiagonalTail A W) {p | (1 / 2 : ℝ) < p.2.re}
  intro p hp
  change (1 / 2 : ℝ) < p.2.re at hp
  let r := ((1 / 2 : ℝ) + p.2.re) / 2
  let R := p.2.re + 1
  have hr : 1 / 2 < r := by dsimp only [r]; linarith
  have hB : closedRealPartBand r R ∈ 𝓝 p := by
    let U : Set (ℝ≥0 × ℂ) := {q | r < q.2.re ∧ q.2.re < R}
    have hRe : Continuous (fun q : ℝ≥0 × ℂ => q.2.re) :=
      Complex.continuous_re.comp continuous_snd
    have hU : IsOpen U := (isOpen_lt continuous_const hRe).inter (isOpen_lt hRe continuous_const)
    have hpU : p ∈ U := ⟨by dsimp only [r]; linarith,by dsimp only [R]; linarith⟩
    exact Filter.mem_of_superset (hU.mem_nhds hpU) fun q h => ⟨h.1.le,h.2.le⟩
  have h := free_kernel_weighted_tail_continuousOn_band A r R hA hr W hW hWBound
    p (mem_of_mem_nhds hB)
  exact (h.continuousAt hB).continuousWithinAt

/-- The fixed physical end integral of the explicit free resolvent
kernel's nonidentity diagonal part is jointly continuous for Re z > 1/2. -/
theorem free_hyperbolic_cylinder_diagonal_tail_continuousOn
    (A : ℝ) (hA : 0 < A) :
    ContinuousOn (fun p : ℝ≥0 × ℂ => ∫ a in Ioi A, ∑' n : {n : ℤ // n ≠ 0},
      freeHyperbolicResolventKernel p.2 (pinchingCylinderDiagonalDisplacement p.1 a n.val))
      {p | (1 / 2 : ℝ) < p.2.re} := by
  simpa only [Complex.ofReal_one,one_mul] using
    free_hyperbolic_cylinder_diagonal_weighted_tail_continuousOn A hA
      (fun _ _ => 1) continuous_const (fun _ _ => by simp)

end WP.V5.Spectral.SchulzeExact
