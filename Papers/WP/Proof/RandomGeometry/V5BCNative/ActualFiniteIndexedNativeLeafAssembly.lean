import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginOrdinaryLeafClockSized
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginUniformLeafNetLaw
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteGridProxySource
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteMarkedContourLaw

/-! Construct the original finite leaf inputs on the further subsequences
of the published BC contour comparison. -/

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

theorem actual_finite_BC_indexed_contour_inputs_of_native_leaf_comparison
    {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)]
    (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop) (F : ClassicalFiniteGeometrySource)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n))
    (code : ∀ n, Ω n → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hCodeLaw : ∀ n, (P n).map (code n) = S.toMeasure)
    {Θ : Type*} [MeasurableSpace Θ] (Q : Measure Θ) [IsProbabilityMeasure Q]
    (coupled : ℕ → Θ → StrictFiniteTree 0) (hCoupled : ∀ n, Measurable (coupled n))
    (hCoupledLaw : ∀ n, 0 < size n → Q.map (coupled n) = strictFiniteBCTreeLaw (size n))
    (heightLimit : Θ → C(I,ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (coupled n w).val)
      atTop (𝓝 (heightLimit w)))
    (δ : ∀ n, Ω n → ℝ) (hδ : ∀ n w, 0 ≤ δ n w)
    (hDelta : ∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0)) :
    (∀ n w (s u : I),
      |((size n+1:ℕ):ℝ)^(-(1/4):ℝ) * orbitDistance (finiteCofiniteGroup F (tree n w)).val
        (actualFiniteContourLeaf (size n) (tree n w) s) (actualFiniteContourLeaf (size n) (tree n w) u) -
        cWP * (chainEDistance (finiteTreeSame 1 (code n w).1) (finiteCost 1 (code n w).2) s u).toReal|
        ≤ δ n w) →
    StrictFiniteBCIndexedContourLeafInputs size F S Ω P tree hTree := by
  intro hDist
  obtain ⟨time,hTime,hWeak,hNear⟩ := actual_finite_origin_Y13_ordinary_leaf_transfer_along_sizes
    P size hSizes F tree hTree hTreeLaw Q coupled hCoupled hCoupledLaw heightLimit hHeight
  obtain ⟨f,_,hZero,_,hOpen⟩ := original_finiteOrigin_indexed_open_visit_windows F
  obtain ⟨η,hη,hNet,hEta⟩ := actualFiniteContourLeaf_net_in_probability_of_open_windows_along_sizes
    P size hSizes F tree hTree hTreeLaw f hZero (fun t ht => by
      obtain ⟨hPeriod,hRows⟩ := hOpen t ht
      refine ⟨hPeriod,?_⟩
      intro i
      obtain ⟨v,w,δ,hV,hW,hAdj,_,hOccupied⟩ := hRows i
      exact ⟨v,w,δ,hV,hW,hAdj,hOccupied⟩)
  let times (n : ℕ) (w : Ω n) := actualFiniteContourLeafTimes (size n) (tree n w)
  let contourTime (n : ℕ) (w : Ω n × ℍ) := time (tree n w.1,w.2)
  let leaf (n : ℕ) (w : Ω n × I) := actualFiniteContourLeaf (size n) (tree n w.1) w.2
  have hTimes (n : ℕ) (i : Fin (size n+1)) : Measurable (fun w => times n w i) :=
    (measurable_actualFiniteContourLeafTimes (size n) i).comp (hTree n)
  have hContour (n : ℕ) : Measurable (contourTime n) := by
    have hPair : Measurable (fun w : Ω n × ℍ => (tree n w.1,w.2)) :=
      ((hTree n).comp measurable_fst).prodMk measurable_snd
    exact hTime.comp hPair
  have hLeaf (n : ℕ) : Measurable (leaf n) := by
    have hPair : Measurable (fun w : Ω n × I => (tree n w.1,w.2)) :=
      ((hTree n).comp measurable_fst).prodMk measurable_snd
    exact (measurable_actualFiniteContourLeaf (size n)).comp hPair
  refine ⟨code,times,contourTime,leaf,η,δ,hTimes,hContour,hCode,hCodeLaw,hLeaf,
      (fun n w t => actualFiniteContourLeaf_mem_core F (size n) (tree n w) t),hη,hδ,hWeak,?_,
      hNet,hDist,hEta,hDelta⟩
  simpa only [Nat.cast_add,Nat.cast_one,times,contourTime,leaf,Function.comp_def] using hNear

/-- The contour height and finite leaf-pair comparison on each coupled
subsequence suffice to construct all the original physical leaf inputs. -/
theorem actual_finite_BC_indexed_contour_inputs_of_coupled_leaf_grid
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n, 0 < size n → Q.map (tree n) = strictFiniteBCTreeLaw (size n))
    (code : ℕ → Ω → LifetimeLabelPaths) (hCode : ∀ n, Measurable (code n))
    (hCodeLaw : ∀ n, Q.map (code n) = S.toMeasure)
    (heightLimit : Ω → C(I,ℝ))
    (hHeight : ∀ᵐ w ∂Q, Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val)
      atTop (𝓝 (heightLimit w)))
    (hProxy : ∀ᵐ w ∂Q,
      Tendsto (fun n => actualFiniteLeafPairProxyError F (size n) (tree n w) (code n w))
        atTop (𝓝 0)) :
    StrictFiniteBCIndexedContourLeafInputs size F S (fun _ => Ω) (fun _ => Q) tree hTree := by
  have hSize : ∀ᵐ w ∂Q, ∀ n : ℕ, 0 < size n → (tree n w).val.1.numLeaves = size n := by
    rw [ae_all_iff]
    intro n
    by_cases hn : 0 < size n
    · have hOnLaw : ∀ᵐ t ∂Q.map (tree n), t.val.1.numLeaves = size n := by
        rw [hTreeLaw n hn]
        exact strict_bc_tree_ae_actual_size (size n) hn
      exact (ae_of_ae_map (hTree n).aemeasurable hOnLaw).mono fun _ hw _ => hw
    · exact Eventually.of_forall fun _ hp => (hn hp).elim
  have hSizeEventual : ∀ᵐ w ∂Q, ∀ᶠ n in atTop, (tree n w).val.1.numLeaves = size n :=
    hSize.mono fun _ hw => (hSizes.eventually (eventually_gt_atTop (0:ℕ))).mono fun n hn => hw n hn
  obtain ⟨δ,hδ,hDist,hDelta⟩ := actualFiniteContourLeaf_distortion_of_coupled_proxy_limit
    Q F S size hSizes tree code hCode hCodeLaw hTree hSizeEventual heightLimit hHeight hProxy
  exact actual_finite_BC_indexed_contour_inputs_of_native_leaf_comparison
    (fun _ => Q) size hSizes F S tree hTree hTreeLaw
    code hCode hCodeLaw Q tree hTree hTreeLaw heightLimit hHeight δ hδ hDelta hDist

end WP.V5.Brownian.BC.WPQStarClassCoupling
