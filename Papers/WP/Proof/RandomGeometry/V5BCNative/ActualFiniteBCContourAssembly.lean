import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteMarkedContourLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginContourTriangleCDF
import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLeafMesh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The actual finite pointed GHP proof of (Y.13) from the individual
published Budd–Curien finite contour estimates. The normalized raw-area
kernel and the metric correspondence use the same realized strict tree. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.Classical.ConditionalTransport WP.V5.Task2.CriticalMoving.Joint
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

private abbrev SLOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  CoherentLift.classicalLift_discrete _ (finiteCofiniteGroup F t).val.property.2

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    IsCancelSMul (finiteStrictLift F t).group ℍ :=
  CoherentLift.classicalLift_free _ (finiteCofiniteGroup F t).val.property.2

local instance (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    Fintype (ParabolicCuspClass (finiteStrictLift F t).group) := by
  let _ : Finite (ParabolicCuspClass (finiteStrictLift F t).group) :=
    finite_parabolicCuspClass _ (finiteStrictLift_area_ne_top F t)
  exact Fintype.ofFinite _

theorem strict_bc_tree_ae_actual_size (n : ℕ) (hn : 0 < n) :
    ∀ᵐ t ∂strictFiniteBCTreeLaw n, (t.val.1.numLeaves = n) := by
  have ht : ∀ᵐ t ∂(strictFiniteBCTreeLaw n).map Subtype.val, t.1.numLeaves = n := by
    rw [strictFiniteBCTreeLaw_map_val n hn,← CriticalNormalization.actual_fixedSize_is_critical_conditioning 0
      ⟨le_rfl,Real.pi_pos⟩ n hn]
    unfold ProbabilityTheory.cond
    exact Measure.ae_smul_measure (ae_restrict_mem (CoefficientRoot.measurableSet_nonrootSize n)) _
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable ht

private theorem contour_count_error_le_leaf_mesh (t : FiniteTree) :
    (16*(contourStackHeight (decode t.1 t.2):ℝ)+2)/(2*(t.1.numLeaves:ℝ)) ≤
      8 * finiteContourLeafMesh t := by
  let N := (t.1.numLeaves:ℝ)
  let H := (contourStackHeight (decode t.1 t.2):ℝ)
  let D := ((finiteContourEdgeVisits t).length:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr t.1.numLeaves_pos
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hD : 0 < D := by
    dsimp only [D]
    rw [finiteContourEdgeVisits_length]
    have hLeaves := t.1.numLeaves_pos
    exact Nat.cast_pos.mpr (by omega)
  have hUpper : D ≤ 4*N := by
    dsimp only [D,N]
    rw [finiteContourEdgeVisits_length]
    exact_mod_cast (Nat.sub_le (4*t.1.numLeaves) 2)
  change (16*H+2)/(2*N) ≤ 8*((4*H+2)/D)
  calc
    _ = (32*H+4)/(4*N) := by field_simp [hN.ne']; ring
    _ ≤ (8*(4*H+2))/(4*N) := div_le_div_of_nonneg_right (by linarith only [hH]) (by positivity)
    _ ≤ (8*(4*H+2))/D := div_le_div_of_nonneg_left (by positivity) hD hUpper
    _ = _ := by rw [mul_div_assoc]

/-- The actual normalized height coupling and a quantitative raw CDF
bound yield the original conditional area law after rounding to the
same labelled leaves. The leaf clock may be read in either orientation. -/
theorem actual_finite_leafTime_law_of_height_and_cdf_along_sizes
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (size : ℕ → ℕ) (hSizeTop : Tendsto size atTop atTop)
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
    (hAbscissa : ∀ u, Measurable (fun t => abscissa t u))
    (leafTimes : ∀ n, StrictFiniteTree 0 → Fin (size n+1) → I)
    (hLeafTimes : ∀ n i, Measurable (fun t => leafTimes n t i))
    (hLeafMesh : ∀ (n : ℕ) (t : StrictFiniteTree 0), t.val.1.numLeaves = size n → ∀ s : I,
      ∃ i, |(s:ℝ)-leafTimes n t i| ≤ finiteContourLeafMesh t.val)
    (hCDF : ∀ n w,
      let g := finiteCofiniteGroup F ∘ tree n
      let hg := (measurable_finiteCofiniteGroup F).comp (hTree n)
      let time (x : Ω n × ℍ) := developedContourTime (abscissa (tree n x.1))
        (((finiteOriginUnitFrame (tree n x.1) (F.realize (tree n x.1)))⁻¹) • finiteOriginLift F (tree n x.1,x.2)).re
      cdfDefect (fullAreaContourTimeKernel g hg time) w ≤ 8 * finiteContourLeafMesh (tree n w).val) :
    let Γ (n : ℕ) (w : Ω n) := finiteCofiniteGroup F (tree n w)
    let hΓ (n : ℕ) := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let times (n : ℕ) (w : Ω n) := leafTimes n (tree n w)
    let contourTime (n : ℕ) (w : Ω n × ℍ) := developedContourTime (abscissa (tree n w.1))
      (((finiteOriginUnitFrame (tree n w.1) (F.realize (tree n w.1)))⁻¹) •
        finiteOriginLift F (tree n w.1,w.2)).re
    let ρ (n : ℕ) := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let _ : ∀ n, IsMarkovKernel (ρ n) := fun n => fullAreaLeafTimeKernel_isMarkov
      (Γ n) (hΓ n) (times n) (fun i => (hLeafTimes n i).comp (hTree n))
      (contourTime n) ((measurable_finiteOriginContourTime F abscissa (fun t => (hMono t).monotone)
        hAbscissa).comp (((hTree n).comp measurable_fst).prodMk measurable_snd))
    WeakInProbabilityToUniform P (fun n => (ρ n).fst) := by
  intro Γ hΓ times contourTime ρ hρ
  let := hρ
  have hTrueP (n : ℕ) (hn : 0 < size n) : ∀ᵐ w ∂P n, (tree n w).val.1.numLeaves = size n := by
    have hLaw : ∀ᵐ t ∂(P n).map (tree n), t.val.1.numLeaves = size n := by
      rw [hTreeLaw n hn]
      exact strict_bc_tree_ae_actual_size (size n) hn
    exact ae_of_ae_map (hTree n).aemeasurable hLaw
  have hTrueQ (n : ℕ) (hn : 0 < size n) : ∀ᵐ w ∂Q, (coupled n w).val.1.numLeaves = size n := by
    have hLaw : ∀ᵐ t ∂Q.map (coupled n), t.val.1.numLeaves = size n := by
      rw [hCoupledLaw n hn]
      exact strict_bc_tree_ae_actual_size (size n) hn
    exact ae_of_ae_map (hCoupled n).aemeasurable hLaw
  have hSizes : ∀ᵐ w ∂Q, ∀ n : ℕ, 0 < size n → (coupled n w).val.1.numLeaves = size n := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 0 < size n
    · exact (hTrueQ n hn).mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ hp => (hn hp).elim
  have hSize : ∀ᵐ w ∂Q, Tendsto (fun n => (coupled n w).val.1.numLeaves) atTop atTop := by
    filter_upwards [hSizes] with w hw
    apply hSizeTop.congr'
    filter_upwards [hSizeTop.eventually (eventually_gt_atTop (0:ℕ))] with n hn
    exact (hw n hn).symm
  have hTime (n : ℕ) : Measurable (contourTime n) :=
    (measurable_finiteOriginContourTime F abscissa (fun t => (hMono t).monotone) hAbscissa).comp
      (((hTree n).comp measurable_fst).prodMk measurable_snd)
  have hTimes (n : ℕ) (i : Fin (size n+1)) : Measurable (fun w => times n w i) :=
    (hLeafTimes n i).comp (hTree n)
  have hLiteral (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => P n {w | ε ≤ finiteContourLeafMesh (tree n w).val}) atTop (𝓝 0) := by
    apply (tendsto_finiteContourLeafMesh_measure_of_normalized_height Q
      (fun n w => (coupled n w).val) (fun n => measurable_subtype_coe.comp (hCoupled n))
      heightLimit hSize hHeight ε hε).congr'
    filter_upwards [hSizeTop.eventually (eventually_gt_atTop (0:ℕ))] with n hn
    let A := {t : StrictFiniteTree 0 | ε ≤ finiteContourLeafMesh t.val}
    have hA : MeasurableSet A := measurableSet_le measurable_const
      (measurable_finiteContourLeafMesh.comp measurable_subtype_coe)
    change Q ((coupled n) ⁻¹' A) = P n ((tree n) ⁻¹' A)
    rw [←Measure.map_apply (hCoupled n) hA,←Measure.map_apply (hTree n) hA,
      hCoupledLaw n hn,hTreeLaw n hn]
  let mesh (n : ℕ) (w : Ω n) :=
    if (tree n w).val.1.numLeaves = size n then finiteContourLeafMesh (tree n w).val else 1
  have hNonneg (n : ℕ) (w : Ω n) : 0 ≤ mesh n w := by
    unfold mesh
    split_ifs
    · unfold finiteContourLeafMesh
      positivity
    · norm_num
  have hMesh (n : ℕ) (w : Ω n) (s : I) : ∃ i, |(s:ℝ)-times n w i| ≤ mesh n w := by
    by_cases hN : (tree n w).val.1.numLeaves = size n
    · rw [show mesh n w = finiteContourLeafMesh (tree n w).val by simp [mesh,hN]]
      exact hLeafMesh n (tree n w) hN s
    · refine ⟨0,?_⟩
      rw [show mesh n w = 1 by simp [mesh,hN],abs_le]
      have hS := s.property
      have hT := (times n w 0).property
      exact ⟨by linarith only [hS.1,hT.2],by linarith only [hS.2,hT.1]⟩
  have hGap (ε : ℝ) (hε : 0 < ε) : Tendsto (fun n => P n {w | ε ≤ mesh n w}) atTop (𝓝 0) := by
    apply (hLiteral ε hε).congr'
    filter_upwards [hSizeTop.eventually (eventually_gt_atTop (0:ℕ))] with n hn
    apply measure_congr
    filter_upwards [hTrueP n hn] with w hw
    simp [mesh,hw]
  apply fullAreaLeafTimeKernel_weak_of_contour_cdf_and_mesh_along_sizes P size Γ hΓ times hTimes
    contourTime hTime mesh hNonneg hMesh hGap
  intro ε hε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hLiteral (ε/8) (by positivity)) (fun _ => bot_le)
  intro n
  apply measure_mono
  intro w hw
  have hError := hCDF n w
  exact (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr (by simpa only [mul_comm] using hw.trans hError)


/-- The natural-size form of the conditional original time law. -/
theorem actual_finite_leafTime_law_of_height_and_cdf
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
    (hAbscissa : ∀ u, Measurable (fun t => abscissa t u))
    (leafTimes : ∀ n, StrictFiniteTree 0 → Fin (n+1) → I)
    (hLeafTimes : ∀ n i, Measurable (fun t => leafTimes n t i))
    (hLeafMesh : ∀ (n : ℕ) (t : StrictFiniteTree 0), t.val.1.numLeaves = n → ∀ s : I,
      ∃ i, |(s:ℝ)-leafTimes n t i| ≤ finiteContourLeafMesh t.val)
    (hCDF : ∀ n w,
      let g := finiteCofiniteGroup F ∘ tree n
      let hg := (measurable_finiteCofiniteGroup F).comp (hTree n)
      let time (x : Ω n × ℍ) := developedContourTime (abscissa (tree n x.1))
        (((finiteOriginUnitFrame (tree n x.1) (F.realize (tree n x.1)))⁻¹) • finiteOriginLift F (tree n x.1,x.2)).re
      cdfDefect (fullAreaContourTimeKernel g hg time) w ≤ 8 * finiteContourLeafMesh (tree n w).val) :
    let Γ (n : ℕ) (w : Ω n) := finiteCofiniteGroup F (tree n w)
    let hΓ (n : ℕ) := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let times (n : ℕ) (w : Ω n) := leafTimes n (tree n w)
    let contourTime (n : ℕ) (w : Ω n × ℍ) := developedContourTime (abscissa (tree n w.1))
      (((finiteOriginUnitFrame (tree n w.1) (F.realize (tree n w.1)))⁻¹) •
        finiteOriginLift F (tree n w.1,w.2)).re
    let ρ (n : ℕ) := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let _ : ∀ n, IsMarkovKernel (ρ n) := fun n => fullAreaLeafTimeKernel_isMarkov
      (Γ n) (hΓ n) (times n) (fun i => (hLeafTimes n i).comp (hTree n))
      (contourTime n) ((measurable_finiteOriginContourTime F abscissa (fun t => (hMono t).monotone)
        hAbscissa).comp (((hTree n).comp measurable_fst).prodMk measurable_snd))
    WeakInProbabilityToUniform P (fun n => (ρ n).fst) := by
  exact actual_finite_leafTime_law_of_height_and_cdf_along_sizes P id tendsto_id F tree hTree hTreeLaw
    Q coupled hCoupled hCoupledLaw heightLimit hHeight abscissa hMono hAbscissa leafTimes hLeafTimes hLeafMesh hCDF

/-- The actual finite-area nearest-leaf conditional laws in (75) follow
from the original normalized contour height and the same physical
radius-two interval incidence. The time mesh is constructed from the
same actual tree, including the root cusp. -/
theorem actual_finite_leafTime_law_of_height_and_radius_two_incidence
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
    (hAbscissa : ∀ u, Measurable (fun t => abscissa t u))
    (hIncidence : ∀ (t : StrictFiniteTree 0) (s u : I) (v : Vertex (.inl t.val)),
      (∀ e : Edge (.inl t.val), finiteContourEdgeWithinTwo t.val v e →
        finiteContourEdgeFullyVisited t.val e s u) →
      ∀ᵐ z ∂triangleProbability,
        (((finiteOriginUnitFrame t (F.realize t))⁻¹) •
          finiteOriginLift F (t,(F.realize t).geometry.atlas.chart v • z.val)).re ∈
            Icc (abscissa t s) (abscissa t u)) :
    let Γ (n : ℕ) (w : Ω n) := finiteCofiniteGroup F (tree n w)
    let hΓ (n : ℕ) := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let times (n : ℕ) (w : Ω n) := actualFiniteContourLeafTimes n (tree n w)
    let contourTime (n : ℕ) (w : Ω n × ℍ) := developedContourTime (abscissa (tree n w.1))
      (((finiteOriginUnitFrame (tree n w.1) (F.realize (tree n w.1)))⁻¹) •
        finiteOriginLift F (tree n w.1,w.2)).re
    let ρ (n : ℕ) := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let _ : ∀ n, IsMarkovKernel (ρ n) := fun n => fullAreaLeafTimeKernel_isMarkov
      (Γ n) (hΓ n) (times n) (fun i => (measurable_actualFiniteContourLeafTimes n i).comp (hTree n))
      (contourTime n) ((measurable_finiteOriginContourTime F abscissa (fun t => (hMono t).monotone)
        hAbscissa).comp (((hTree n).comp measurable_fst).prodMk measurable_snd))
    WeakInProbabilityToUniform P (fun n => (ρ n).fst) := by
  apply actual_finite_leafTime_law_of_height_and_cdf P F tree hTree hTreeLaw
    Q coupled hCoupled hCoupledLaw heightLimit hHeight abscissa hMono hAbscissa
    actualFiniteContourLeafTimes measurable_actualFiniteContourLeafTimes
  · intro n t hN x
    obtain ⟨i,hi⟩ := actualFiniteContourLeafTimes_mesh t x
    exact ⟨Fin.cast (congrArg (·+1) hN) i,hi⟩
  · intro n w
    exact (actual_fullAreaContourTimeKernel_cdfDefect_le_count_error F (tree n) (hTree n)
      abscissa hMono hAbscissa w (hIncidence (tree n w))).trans
        (contour_count_error_le_leaf_mesh (tree n w).val)

private theorem finite_BC_net_scale_tendsto :
    Tendsto (fun n : ℕ => (((n+1 : ℕ) : ℝ)) ^ (-(1/4:ℝ)) *
      (19 * Real.log (((n+1 : ℕ) : ℝ)) ^ 2 + Real.log (8 * (((n+1 : ℕ) : ℝ))) + 2))
      atTop (𝓝 0) := by
  let x (n : ℕ) := ((n+1 : ℕ) : ℝ)
  let s (n : ℕ) := x n ^ (-(1/4:ℝ))
  have hx (n : ℕ) : 0 < x n := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hxInf : Tendsto x atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hs : Tendsto s atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)).comp hxInf
  have hlog : Tendsto (fun n => s n * Real.log (x n)) atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp hxInf).congr
    intro n
    change Real.log (x n) / x n ^ (1/4:ℝ) = x n ^ (-(1/4:ℝ)) * Real.log (x n)
    rw [Real.rpow_neg (hx n).le,div_eq_mul_inv,mul_comm]
  have hsq : Tendsto (fun n => s n * Real.log (x n)^2) atTop (𝓝 0) := by
    apply ((isLittleO_log_rpow_rpow_atTop 2
      (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp hxInf).congr
    intro n
    change Real.log (x n) ^ (2:ℝ) / x n ^ (1/4:ℝ) = x n ^ (-(1/4:ℝ)) * Real.log (x n)^2
    norm_cast
    rw [Real.rpow_neg (hx n).le,div_eq_mul_inv,mul_comm]
  have hsum := ((hsq.const_mul (19:ℝ)).add hlog).add (hs.mul_const (Real.log 8 + 2))
  simp only [mul_zero,add_zero,zero_mul] at hsum
  apply hsum.congr
  intro n
  change 19 * (s n * Real.log (x n)^2) + s n * Real.log (x n) + s n * (Real.log 8 + 2) =
    s n * (19 * Real.log (x n) ^ 2 + Real.log (8 * x n) + 2)
  rw [Real.log_mul (by norm_num) (hx n).ne']
  ring

/-- The finite compact GHP and full-area global GP limits from the ordinary BC source
on the literal original WP laws. The abscissa is the jointly measurable
monotone development coordinate of the BC contour on the same tree.
Both laws use its inverse in the original unit frame.

The remaining source hypotheses are BC Prop. 39 and (73) on the true
horocycles, the common finite proxy comparison (68), the annealed
horocycle distance (74), and the conditional area-time law (75). The
representative, core covering, distance correction, and common
pointed metric and area coupling are constructed by the proof. -/
theorem actual_finite_marked_Y13_of_BC_developed_sources
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n > 0, (P n).map (tree n) = strictFiniteBCTreeLaw n)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hCodeLaw : ∀ n, (P n).map (code n) = S.toMeasure)
    (abscissa : StrictFiniteTree 0 → I → ℝ) (hMono : ∀ t, Monotone (abscissa t))
    (hAbscissa : ∀ u, Measurable (fun t => abscissa t u))
    (good : ∀ n, Set (Ω n))
    (hGood : Tendsto (fun n => P n (good n)ᶜ) atTop (𝓝 0))
    (err : ∀ n, Ω n → ℝ) :
    let Γ (n : ℕ) (w : Ω n) := finiteCofiniteGroup F (tree n w)
    let hΓ (n : ℕ) := (measurable_finiteCofiniteGroup F).comp (hTree n)
    let l (n : ℕ) (w : Ω n) := finiteStrictLift F (tree n w)
    let s (n : ℕ) := (((n+1 : ℕ) : ℝ))^(-(1/4:ℝ))
    let X (n : ℕ) (w : Ω n) := range (originalSphereUnitCuspProjection (l n w).group)
    let H (n : ℕ) (w : Ω n) (j : Fin ((tree n w).val.1.numLeaves+2))
        (x : SLOrbitSurface (l n w).group) :=
      liftForward (Γ n w).val (l n w) x ∈ cuspUnitHorocycle (F.realize (tree n w)).cusps j
    let d (n : ℕ) := 19 * Real.log (((n+1 : ℕ) : ℝ)) ^ 2
    let e (n : ℕ) := Real.log (8 * (((n+1 : ℕ) : ℝ)))
    let times (n : ℕ) (w : Ω n) := actualFiniteContourLeafTimes n (tree n w)
    let time (q : StrictFiniteTree 0 × ℍ) :=
      developedContourTime (abscissa q.1)
        (((finiteOriginUnitFrame q.1 (F.realize q.1))⁻¹) • finiteOriginLift F q).re
    let contourTime (n : ℕ) (w : Ω n × ℍ) := time (tree n w.1,w.2)
    let ρ (n : ℕ) := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let _ : ∀ n, IsMarkovKernel (ρ n) := fun n => fullAreaLeafTimeKernel_isMarkov
      (Γ n) (hΓ n) (times n) (fun i => (measurable_actualFiniteContourLeafTimes n i).comp (hTree n))
      (contourTime n) ((measurable_finiteOriginContourTime F abscissa hMono hAbscissa).comp
        (((hTree n).comp measurable_fst).prodMk measurable_snd))
    let D (n : ℕ) (w : Ω n × (I × ℍ)) :=
      infDist (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w.1).group w.2.2)
        (actualFiniteContourHorocycle F n (tree n w.1) w.2.1)
    let bm (n : ℕ) (w : Ω n) (t u : I) :=
      cWP * (chainEDistance (finiteTreeSame 1 (code n w).1) (finiteCost 1 (code n w).2) t u).toReal
    (∀ n w, w ∈ good n → ∀ x ∈ X n w, ∃ j y, H n w j y ∧ dist x y ≤ d n) →
    (∀ n w, w ∈ good n →
      ∃ (j : Fin ((tree n w).val.1.numLeaves+1)) (u v : SLOrbitSurface (l n w).group),
        H n w ⟨(tree n w).val.1.numLeaves+1,by omega⟩ u ∧ H n w ⟨j.val,by omega⟩ v ∧ dist u v ≤ e n) →
    (∀ n w t u, |s n * actualFiniteContourProxyDistance F n (tree n w) t u - bm n w t u| ≤ err n w) →
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < err n w}) atTop (𝓝 0)) →
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n) {w | ε < s n * D n w}) atTop (𝓝 0)) →
    WeakInProbabilityToUniform P (fun n => (ρ n).fst) →
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
    let ν := V.map (fun w => toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2))
    StrictFiniteBCContourLeafInputs F S Ω P tree hTree ∧
      Tendsto (fun k : ℕ => finiteMarkedPaperCompactLaw F (k+2) (by omega)) atTop (𝓝 ν) ∧
      Tendsto (fun k : ℕ => finiteMarkedPaperFullGPLaw F (k+2) (by omega))
        atTop (𝓝 (ν.map compactToCompleteFiniteGP)) := by
  intro Γ hΓ l s X H d e times time contourTime ρ _ D bm hDensity hOrigin hProxy hErr hNear hUniform V ν
  let goodSize (n : ℕ) := good n ∩ {w | (tree n w).val.1.numLeaves = n}
  have hGoodSize : Tendsto (fun n => P n (goodSize n)ᶜ) atTop (𝓝 0) := by
    apply hGood.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hA : ∀ᵐ t ∂(P n).map (tree n), t.val.1.numLeaves = n := by
      rw [hTreeLaw n hn]
      exact strict_bc_tree_ae_actual_size n hn
    have hSize : ∀ᵐ w ∂P n, (tree n w).val.1.numLeaves = n :=
      ae_of_ae_map (hTree n).aemeasurable hA
    apply measure_congr
    filter_upwards [hSize] with w hw
    simp [goodSize,hw]
  have hd (n : ℕ) : 0 ≤ d n := by dsimp [d]; positivity
  have he (n : ℕ) : 0 ≤ e n := by
    apply Real.log_nonneg
    have hx : (1:ℝ) ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    change (1:ℝ) ≤ 8 * ((n+1 : ℕ) : ℝ)
    linarith only [hx]
  obtain ⟨η,hη,hNet,hEta⟩ := actualFiniteContourLeaf_net_in_probability P F tree d e hd he
    goodSize hGoodSize (fun _ _ hw => hw.2) finite_BC_net_scale_tendsto
    (fun n w hw => hDensity n w hw.1) (fun n w hw => hOrigin n w hw.1)
  obtain ⟨δ,hδ,hDist,hDelta⟩ := actualFiniteContourLeaf_distortion_of_proxy P F tree code err hProxy hErr
  have hTimes (n : ℕ) (i : Fin (n+1)) : Measurable (fun w => times n w i) :=
    (measurable_actualFiniteContourLeafTimes n i).comp (hTree n)
  have hTimeBase : Measurable time := measurable_finiteOriginContourTime F abscissa hMono hAbscissa
  have hTime (n : ℕ) : Measurable (contourTime n) := by
    let p (w : Ω n × ℍ) := (tree n w.1,w.2)
    have hp : Measurable p := ((hTree n).comp measurable_fst).prodMk measurable_snd
    change Measurable (time ∘ p)
    exact hTimeBase.comp hp
  let leaf (n : ℕ) (w : Ω n × I) := actualFiniteContourLeaf n (tree n w.1) w.2
  have hLeaf (n : ℕ) : Measurable (leaf n) := by
    let p (w : Ω n × I) := (tree n w.1,w.2)
    have hp : Measurable p := ((hTree n).comp measurable_fst).prodMk measurable_snd
    change Measurable ((fun q : StrictFiniteTree 0 × I => actualFiniteContourLeaf n q.1 q.2) ∘ p)
    exact (measurable_actualFiniteContourLeaf n).comp hp
  have hActualNear := actualFiniteContourLeaf_near_of_horocycle_distance P F tree hTree contourTime hTime hNear
  have hSource : StrictFiniteBCContourLeafInputs F S Ω P tree hTree :=
    ⟨code,times,contourTime,leaf,η,δ,hTimes,hTime,hCode,hCodeLaw,hLeaf,
      (fun n w t => actualFiniteContourLeaf_mem_core F n (tree n w) t),hη,hδ,hUniform,hActualNear,
      hNet,hDist,hEta,hDelta⟩
  have hGHP := actual_finite_marked_Y13_of_contour_leaf_inputs F S Ω P tree hTree hTreeLaw hSource
  have hGP := actual_finite_marked_full_gp_law_of_normalized_compact_limit F ν hGHP
  rw [show (fun k : ℕ => finiteMarkedPaperCompactLaw F (k+2) (by omega)) =
    (fun k : ℕ => finiteMarkedNormalizedCompactLaw F (k+1) (by omega)) by
      funext k
      unfold finiteMarkedPaperCompactLaw
      congr 1]
  rw [show (fun k : ℕ => finiteMarkedPaperFullGPLaw F (k+2) (by omega)) =
    (fun k : ℕ => finiteMarkedNormalizedFullGPLaw F (k+1) (by omega)) by
      funext k
      unfold finiteMarkedPaperFullGPLaw
      congr 1]
  exact ⟨hSource,hGHP,hGP⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
