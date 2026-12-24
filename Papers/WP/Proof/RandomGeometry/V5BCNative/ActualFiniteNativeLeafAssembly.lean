import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOrdinaryLeafClock
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginUniformLeafNetLaw

/-! The original finite compact GHP and full GP comparison consumes
the constructed physical leaf coupling and the actual core net. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal NNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation
open WP.V5.Brownian WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.Classical.ConditionalTransport

attribute [local irreducible] actualFiniteContourLeaf

/-- On the original WP source, the actual core net and the joint area
and contour-time law are supplied by the geometric proofs. The remaining
metric input is the true finite Brownian proxy comparison on that source. -/
theorem actual_finite_marked_Y13_of_native_leaf_comparison
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (F : ClassicalFiniteGeometrySource)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n > 0, (P n).map (tree n) = strictFiniteBCTreeLaw n)
    (code : ∀ n, Ω n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hCodeLaw : ∀ n, (P n).map (code n) = S.toMeasure)
    {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (coupled : ℕ → Θ → StrictFiniteTree 0) (hCoupled : ∀ n, Measurable (coupled n))
    (hCoupledLaw : ∀ n > 0, Q.map (coupled n) = strictFiniteBCTreeLaw n)
    (heightLimit : Θ → C(I,ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (coupled n w).val)
      atTop (𝓝 (heightLimit w)))
    (δ : ∀ n, Ω n → ℝ) (hδ : ∀ n w, 0 ≤ δ n w)
    (hDelta : ∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) :
    (∀ n w (s u : I),
      |((n+1:ℕ):ℝ)^(-(1/4):ℝ) * orbitDistance (finiteCofiniteGroup F (tree n w)).val
        (actualFiniteContourLeaf n (tree n w) s) (actualFiniteContourLeaf n (tree n w) u) -
        cWP * (chainEDistance (finiteTreeSame 1 (code n w).1) (finiteCost 1 (code n w).2) s u).toReal|
        ≤ δ n w) →
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
    let ν := V.map (fun w => toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2))
    StrictFiniteBCContourLeafInputs F S Ω P tree hTree ∧
      Tendsto (fun k : ℕ => finiteMarkedPaperCompactLaw F (k+2) (by omega)) atTop (𝓝 ν) ∧
      Tendsto (fun k : ℕ => finiteMarkedPaperFullGPLaw F (k+2) (by omega))
        atTop (𝓝 (ν.map compactToCompleteFiniteGP)) := by
  intro hDist V ν
  obtain ⟨time,hTime,hWeak,hNear⟩ := actual_finite_origin_Y13_ordinary_leaf_transfer
    P F tree hTree hTreeLaw Q coupled hCoupled hCoupledLaw heightLimit hHeight
  obtain ⟨f,_,hZero,_,hOpen⟩ := original_finiteOrigin_indexed_open_visit_windows F
  obtain ⟨η,hη,hNet,hEta⟩ := actualFiniteContourLeaf_net_in_probability_of_open_windows
    P F tree hTree hTreeLaw f hZero (fun t ht => by
      obtain ⟨hPeriod,hRows⟩ := hOpen t ht
      refine ⟨hPeriod,?_⟩
      intro i
      obtain ⟨v,w,δ,hV,hW,hAdj,_,hOccupied⟩ := hRows i
      exact ⟨v,w,δ,hV,hW,hAdj,hOccupied⟩)
  let times (n : ℕ) (w : Ω n) := actualFiniteContourLeafTimes n (tree n w)
  let contourTime (n : ℕ) (w : Ω n × ℍ) := time (tree n w.1,w.2)
  let leaf (n : ℕ) (w : Ω n × I) := actualFiniteContourLeaf n (tree n w.1) w.2
  have hTimes (n : ℕ) (i : Fin (n+1)) : Measurable (fun w => times n w i) :=
    (measurable_actualFiniteContourLeafTimes n i).comp (hTree n)
  have hContour (n : ℕ) : Measurable (contourTime n) := by
    have hPair : Measurable (fun w : Ω n × ℍ => (tree n w.1,w.2)) :=
      ((hTree n).comp measurable_fst).prodMk measurable_snd
    exact hTime.comp hPair
  have hLeaf (n : ℕ) : Measurable (leaf n) := by
    have hPair : Measurable (fun w : Ω n × I => (tree n w.1,w.2)) :=
      ((hTree n).comp measurable_fst).prodMk measurable_snd
    exact (measurable_actualFiniteContourLeaf n).comp hPair
  have hSource : StrictFiniteBCContourLeafInputs F S Ω P tree hTree := by
    refine ⟨code,times,contourTime,leaf,η,δ,hTimes,hContour,hCode,hCodeLaw,hLeaf,
      (fun n w t => actualFiniteContourLeaf_mem_core F n (tree n w) t),hη,hδ,hWeak,?_,
      hNet,hDist,hEta,hDelta⟩
    simpa only [id_eq,Nat.cast_add,Nat.cast_one,times,contourTime,leaf,Function.comp_def] using hNear
  have hGHP := actual_finite_marked_Y13_of_contour_leaf_inputs F S Ω P tree hTree hTreeLaw hSource
  have hGP := actual_finite_marked_full_gp_law_of_normalized_compact_limit F ν hGHP
  have hc : (fun k : ℕ => finiteMarkedPaperCompactLaw F (k+2) (by omega)) =
      (fun k : ℕ => finiteMarkedNormalizedCompactLaw F (k+1) (by omega)) := by
    funext k
    unfold finiteMarkedPaperCompactLaw
    congr 1
  have hp : (fun k : ℕ => finiteMarkedPaperFullGPLaw F (k+2) (by omega)) =
      (fun k : ℕ => finiteMarkedNormalizedFullGPLaw F (k+1) (by omega)) := by
    funext k
    unfold finiteMarkedPaperFullGPLaw
    congr 1
  rw [hc,hp]
  exact ⟨hSource,hGHP,hGP⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
