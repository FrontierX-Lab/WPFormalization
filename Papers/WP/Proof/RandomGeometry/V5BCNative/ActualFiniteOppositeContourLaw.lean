import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteBCContourAssembly
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourOppositeWindows

/-! The original rounded area-time law from a bound on the physical
positive-abscissa windows, with every original marked leaf retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Brownian
open WP.V5.Brownian.Classical.ConditionalTransport

private theorem original_angular_count_error_le_leaf_mesh (t : FiniteTree) :
    (16*(contourStackHeight (decode t.1 t.2):ℝ)+3)/(2*(t.1.numLeaves:ℝ)) ≤
      8*finiteContourLeafMesh t := by
  let N := (t.1.numLeaves:ℝ)
  let H := (contourStackHeight (decode t.1 t.2):ℝ)
  let D := ((finiteContourEdgeVisits t).length:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr t.1.numLeaves_pos
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have hD : 0 < D := by
    dsimp only [D]
    rw [finiteContourEdgeVisits_length,Nat.cast_pos]
    have hL := t.1.numLeaves_pos
    omega
  have hUpper : D ≤ 4*N := by
    dsimp only [D,N]
    rw [finiteContourEdgeVisits_length]
    exact_mod_cast (Nat.sub_le (4*t.1.numLeaves) 2)
  change (16*H+3)/(2*N) ≤ 8*((4*H+2)/D)
  calc
    _ = (32*H+6)/(4*N) := by field_simp [hN.ne']; ring
    _ ≤ (8*(4*H+2))/(4*N) := div_le_div_of_nonneg_right (by linarith only [hH]) (by positivity)
    _ ≤ (8*(4*H+2))/D := div_le_div_of_nonneg_left (by positivity) hD hUpper
    _ = _ := by rw [mul_div_assoc]

/-- A pointwise lower bound on actual physical contour-time windows
implies (75) on the same original finite WP area sample. The normalized
height coupling and the physical opposite leaf clock use the same tree. -/
theorem actual_finite_opposite_leafTime_law_of_height_and_interval_lower_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n))
    {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (coupled : ℕ → Θ → StrictFiniteTree 0) (hCoupled : ∀ n, Measurable (coupled n))
    (hCoupledLaw : ∀ n, 0 < size n → Q.map (coupled n) = strictFiniteBCTreeLaw (size n))
    (heightLimit : Θ → C(I,ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (coupled n w).val)
      atTop (𝓝 (heightLimit w)))
    (abscissa : StrictFiniteTree 0 → I → ℝ) (hMono : ∀ t, StrictMono (abscissa t))
    (hAbscissa : ∀ u, Measurable (fun t => abscissa t u)) :
    let time (x : StrictFiniteTree 0 × ℍ) := developedContourTime (abscissa x.1)
      (((finiteOriginUnitFrame x.1 (F.realize x.1))⁻¹) • finiteOriginLift F x).re
    let raw := fullAreaContourTimeKernel (finiteCofiniteGroup F) (measurable_finiteCofiniteGroup F) time
    (∀ (t : StrictFiniteTree 0) (s u : I),
      (u:ℝ)-(s:ℝ) - (16*(contourStackHeight (decode t.val.1 t.val.2):ℝ)+3)/(2*(t.val.1.numLeaves:ℝ)) ≤
        (raw t).real (Icc s u)) →
    let Γ (n : ℕ) (w : Ω n) := finiteCofiniteGroup F (tree n w)
    let hΓ (n : ℕ) := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let times (n : ℕ) (w : Ω n) := actualOppositeContourLeafTimes (size n) (tree n w)
    let contourTime (n : ℕ) (w : Ω n × ℍ) := time (tree n w.1,w.2)
    let ρ (n : ℕ) := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let _ : ∀ n, IsMarkovKernel (ρ n) := fun n => fullAreaLeafTimeKernel_isMarkov
      (Γ n) (hΓ n) (times n) (fun i => (measurable_actualOppositeContourLeafTimes (size n) i).comp (hTree n))
      (contourTime n) ((measurable_finiteOriginContourTime F abscissa (fun t => (hMono t).monotone)
        hAbscissa).comp (((hTree n).comp measurable_fst).prodMk measurable_snd))
    WeakInProbabilityToUniform P (fun n => (ρ n).fst) := by
  intro time raw hInterval
  have hBase : Measurable time := measurable_finiteOriginContourTime F abscissa
    (fun t => (hMono t).monotone) hAbscissa
  let _ : IsMarkovKernel raw := fullAreaContourTimeKernel_isMarkov _ _ _ hBase
  apply actual_finite_leafTime_law_of_height_and_cdf_along_sizes P size hSizes F tree hTree hTreeLaw
    Q coupled hCoupled hCoupledLaw heightLimit hHeight abscissa hMono hAbscissa
    (fun n => actualOppositeContourLeafTimes (size n))
    (fun n => measurable_actualOppositeContourLeafTimes (size n))
  · intro n t hN s
    obtain ⟨i,hi⟩ := actualOppositeContourLeafTimes_mesh t s
    exact ⟨Fin.cast (congrArg (·+1) hN) i,hi⟩
  · intro n w Γ hΓ f
    have hf : Measurable f := hBase.comp (((hTree n).comp measurable_fst).prodMk measurable_snd)
    have he : fullAreaContourTimeKernel Γ hΓ f w = raw (tree n w) := by
      rw [fullAreaContourTimeKernel_apply _ _ _ hf]
      exact (fullAreaContourTimeKernel_apply (finiteCofiniteGroup F)
        (measurable_finiteCofiniteGroup F) time hBase (tree n w)).symm
    have hCDF : cdfDefect (fullAreaContourTimeKernel Γ hΓ f) w = cdfDefect raw (tree n w) := by
      simp only [cdfDefect,he]
    rw [hCDF]
    let t := tree n w
    let e := (16*(contourStackHeight (decode t.val.1 t.val.2):ℝ)+3)/(2*(t.val.1.numLeaves:ℝ))
    have he0 : 0 ≤ e := by dsimp only [e]; positivity
    exact (raw_cdf_defect_le_of_interval_lower raw t e he0 (hInterval t)).trans
      (original_angular_count_error_le_leaf_mesh t.val)


/-- The natural-size form of the original opposite leaf clock. -/
theorem actual_finite_opposite_leafTime_law_of_height_and_interval_lower
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (F : ClassicalFiniteGeometrySource)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n > 0, (P n).map (tree n) = strictFiniteBCTreeLaw n)
    {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (coupled : ℕ → Θ → StrictFiniteTree 0) (hCoupled : ∀ n, Measurable (coupled n))
    (hCoupledLaw : ∀ n > 0, Q.map (coupled n) = strictFiniteBCTreeLaw n)
    (heightLimit : Θ → C(I,ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (coupled n w).val)
      atTop (𝓝 (heightLimit w)))
    (abscissa : StrictFiniteTree 0 → I → ℝ) (hMono : ∀ t, StrictMono (abscissa t))
    (hAbscissa : ∀ u, Measurable (fun t => abscissa t u)) :
    let time (x : StrictFiniteTree 0 × ℍ) := developedContourTime (abscissa x.1)
      (((finiteOriginUnitFrame x.1 (F.realize x.1))⁻¹) • finiteOriginLift F x).re
    let raw := fullAreaContourTimeKernel (finiteCofiniteGroup F) (measurable_finiteCofiniteGroup F) time
    (∀ (t : StrictFiniteTree 0) (s u : I),
      (u:ℝ)-(s:ℝ) - (16*(contourStackHeight (decode t.val.1 t.val.2):ℝ)+3)/(2*(t.val.1.numLeaves:ℝ)) ≤
        (raw t).real (Icc s u)) →
    let Γ (n : ℕ) (w : Ω n) := finiteCofiniteGroup F (tree n w)
    let hΓ (n : ℕ) := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let times (n : ℕ) (w : Ω n) := actualOppositeContourLeafTimes n (tree n w)
    let contourTime (n : ℕ) (w : Ω n × ℍ) := time (tree n w.1,w.2)
    let ρ (n : ℕ) := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let _ : ∀ n, IsMarkovKernel (ρ n) := fun n => fullAreaLeafTimeKernel_isMarkov
      (Γ n) (hΓ n) (times n) (fun i => (measurable_actualOppositeContourLeafTimes n i).comp (hTree n))
      (contourTime n) ((measurable_finiteOriginContourTime F abscissa (fun t => (hMono t).monotone)
        hAbscissa).comp (((hTree n).comp measurable_fst).prodMk measurable_snd))
    WeakInProbabilityToUniform P (fun n => (ρ n).fst) := by
  exact actual_finite_opposite_leafTime_law_of_height_and_interval_lower_along_sizes P id tendsto_id F
    tree hTree hTreeLaw Q coupled hCoupled hCoupledLaw heightLimit hHeight abscissa hMono hAbscissa

end WP.V5.Brownian.BC.WPQStarClassCoupling
