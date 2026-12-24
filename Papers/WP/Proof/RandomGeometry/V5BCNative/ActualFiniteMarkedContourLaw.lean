import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafSource
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteFullAreaGP
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteMarkAreaKernel
import Papers.WP.Proof.RandomGeometry.V5BCNative.MeasuredSphereFiniteSourceProof

/-! Apply the finite Brownian comparison to the original strict finite
source, while allowing auxiliary randomness in the coupled Brownian code. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal MatrixGroups UpperHalfPlane unitInterval ProbabilityTheory

namespace WP.V5.Brownian.BC.WPQStarClassCoupling

open Common WP.V5.Brownian.BC.Geometry FiniteWPAreaLaw
open WP.V5.MeasuredGeometry WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1
open WP.V5.Brownian.AnalyticClosure WP.V5.Brownian.TangentCoding
open WP.V5.Brownian.Classical.ConditionalTransport
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType

private abbrev SLOrbitSurface := WP.Geometry.HyperbolicModel.OrbitSurface

local instance strictContourLiftDiscrete (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    DiscreteTopology (finiteStrictLift F t).group :=
  CoherentLift.lift_discrete _ (finiteStrictLift F t)

local instance strictContourLiftFree (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    IsCancelSMul (finiteStrictLift F t).group ℍ := by
  let := CoherentLift.native_free_of_torsionFree _ (finiteCofiniteGroup F t).val.property.2
  exact CoherentLift.lift_free _ (finiteStrictLift F t)

local instance strictContourLiftCusps (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0) :
    Fintype (ParabolicCuspClass (finiteStrictLift F t).group) := by
  let _ : Finite (ParabolicCuspClass (finiteStrictLift F t).group) :=
    finite_parabolicCuspClass _ (finiteStrictLift_area_ne_top F t)
  exact Fintype.ofFinite _

/-- The published normalized contour comparison and nearest-leaf inputs
on the actual strict finite realization. The model path and the original
finite tree may be sampled together. The bounds are the finite BC source
estimates, with the unprojected root sampled by its actual Dirichlet kernel. -/
def StrictFiniteBCIndexedContourLeafInputs (size : ℕ → ℕ) (F : ClassicalFiniteGeometrySource)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n)) : Prop :=
  let Γ n w := finiteCofiniteGroup F (tree n w)
  let hΓ n := (measurable_finiteCofiniteGroup F).comp (hTree n)
  let l n w := finiteStrictLift F (tree n w)
  let s (n : ℕ) := ((size n+1 : ℕ) : ℝ)^(-(1/4:ℝ))
  ∃ (code : ∀ n, Ω n → LifetimeLabelPaths) (times : ∀ n, Ω n → Fin (size n+1) → I)
    (contourTime : ∀ n, Ω n × ℍ → I) (leaf : ∀ n, Ω n × I → ℍ)
    (η δ : ∀ n, Ω n → ℝ)
    (hTimes : ∀ n i, Measurable (fun w => times n w i))
    (hContour : ∀ n, Measurable (contourTime n)),
    (∀ n, Measurable (code n)) ∧ (∀ n, (P n).map (code n) = S.toMeasure) ∧
    (∀ n, Measurable (leaf n)) ∧
    (∀ n w t, WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w).group
        (leaf n (w,t)) ∈ range (originalSphereUnitCuspProjection (l n w).group)) ∧
    (∀ n w, 0 ≤ η n w) ∧ (∀ n w, 0 ≤ δ n w) ∧
    let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
    let _ : ∀ n, IsMarkovKernel (ρ n) := fun n =>
      fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n) (contourTime n) (hContour n)
    let near (n : ℕ) (w : Ω n) (t : I) (x : ℍ) := s n * orbitDistance (Γ n w).val x (leaf n (w,t))
    let bm (n : ℕ) (w : Ω n) (t u : I) :=
      cWP * (chainEDistance (finiteTreeSame 1 (code n w).1) (finiteCost 1 (code n w).2) t u).toReal
    WeakInProbabilityToUniform P (fun n => (ρ n).fst) ∧
    (∀ ε > 0, Tendsto (fun n => (P n ⊗ₘ ρ n) {w | ε < near n w.1 w.2.1 w.2.2}) atTop (𝓝 0)) ∧
    (∀ n w (x : SLOrbitSurface (l n w).group),
      x ∈ range (originalSphereUnitCuspProjection (l n w).group) →
        ∃ t, s n * dist x (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l n w).group
          (leaf n (w,t))) ≤ η n w) ∧
    (∀ n w t u, |near n w u (leaf n (w,t)) - bm n w t u| ≤ δ n w) ∧
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < η n w}) atTop (𝓝 0)) ∧
    (∀ ε > 0, Tendsto (fun n => P n {w | ε < δ n w}) atTop (𝓝 0))

/-- The consecutive-size form of the original source conditions. -/
def StrictFiniteBCContourLeafInputs (F : ClassicalFiniteGeometrySource)
    (S : ProbabilityMeasure LifetimeLabelPaths)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n)) : Prop :=
  StrictFiniteBCIndexedContourLeafInputs id F S Ω P tree hTree

/-- The finite normalized weak limit on the original strict marked law
of §21.1 follows from the published finite contour/leaf geometry on its
own underlying tree law. The root resampling creates the same physical
mark law by the exact area-kernel identification. -/
theorem actual_finite_marked_Y13_of_contour_leaf_inputs_along_sizes
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n, 0 < size n → (P n).map (tree n) = strictFiniteBCTreeLaw (size n))
    (hSource : StrictFiniteBCIndexedContourLeafInputs size F S Ω P tree hTree) :
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
    Tendsto (fun k => if hk : 0 < size k then finiteMarkedNormalizedCompactLaw F (size k) hk
      else finiteMarkedNormalizedCompactLaw F 1 zero_lt_one) atTop
      (𝓝 (V.map (fun w => toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2)))) := by
  intro V
  obtain ⟨code,times,contourTime,leaf,η,δ,hTimes,hContour,hCode,hCodeLaw,hLeaf,hKeep,
    hη,hδ,hWeak,hNear,hNet,hDist,hEta,hDelta⟩ := hSource
  let Γ (n : ℕ) (w : Ω n) := finiteCofiniteGroup F (tree n w)
  let hΓ (n : ℕ) : Measurable (Γ n) := (measurable_finiteCofiniteGroup F).comp (hTree n)
  let l (n : ℕ) (w : Ω n) := finiteStrictLift F (tree n w)
  let hArea (n : ℕ) (w : Ω n) := finiteStrictLift_area_ne_top F (tree n w)
  let _ (n : ℕ) (w : Ω n) : Fintype (ParabolicCuspClass (l n w).group) :=
    strictContourLiftCusps F (tree n w)
  let ρ n := fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n)
  let _ : ∀ n, IsMarkovKernel (ρ n) := fun n =>
    fullAreaLeafTimeKernel_isMarkov (Γ n) (hΓ n) (times n) (hTimes n) (contourTime n) (hContour n)
  have hFinite := original_finite_sphere_ghp_law_and_full_gp_error_of_contour_leaf_inputs_along_sizes
    size hSize P Γ hΓ l hArea S
    code hCode hCodeLaw times hTimes contourTime hContour leaf hLeaf hKeep η δ hη hδ
  obtain ⟨R,hR,hPair,_,hX,hLaw,_⟩ := hFinite hWeak hNear hNet hDist hEta hDelta
  let _ : ∀ n, IsMarkovKernel (R n) := hR
  have hPhysical (n : ℕ) (w : Ω n) : (R n w).map Prod.snd = fullAreaUpstairsKernel (Γ n w) := by
    let f (p : I × ℍ) := (quantile (ρ n).fst w p.1,p.2)
    have hf : Measurable f := ((measurable_quantile (ρ n).fst).comp
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd
    have he := congrArg (Measure.map (Prod.snd : I × ℍ → ℍ)) (hPair n w)
    change ((R n w).map f).map Prod.snd = (ρ n w).map Prod.snd at he
    rw [Measure.map_map measurable_snd hf] at he
    change (R n w).map Prod.snd = (ρ n w).map Prod.snd at he
    have hChoice : Measurable (fun z : ℍ => (nearestLeafTime (times n w) (contourTime n (w,z)),z)) :=
      (measurable_nearestLeafTime (fun _ : ℍ => times n w) (fun z => contourTime n (w,z))
        (fun _ => measurable_const) ((hContour n).comp measurable_prodMk_left)).prodMk measurable_id
    rw [he]
    change (fullAreaLeafTimeKernel (Γ n) (hΓ n) (times n) (contourTime n) w).map Prod.snd = _
    rw [fullAreaLeafTimeKernel_apply (Γ n) (hΓ n) (times n) (hTimes n) (contourTime n)
      (hContour n),Measure.map_map measurable_snd hChoice]
    exact Measure.map_id
  apply hLaw.congr'
  filter_upwards [hSize.eventually (eventually_gt_atTop (0 : ℕ))] with k hk
  let n := size k
  have hn : 0 < n := hk
  simp only [dite_eq_left hk]
  let s := ((n+1 : ℕ) : ℝ)^(-(1/4:ℝ))
  let d := ((n+1 : ℕ) : ℝ)^(1/4:ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
  have hd : 0 < d := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) _
  have he : s = d⁻¹ := Real.rpow_neg (Nat.cast_nonneg _) _
  apply Subtype.ext
  change (P k ⊗ₘ R k).map (fun w : Ω k × (I × ℍ) =>
    toCompactGHP (originalSphereScaledTrimPointedMeasured (l k w.1).group
      (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l k w.1).group w.2.2)
      (hArea k w.1) s hs)) = (finiteMarkedNormalizedCompactLaw F n hn).toMeasure
  have hScale := congrArg (fun a : Ioi (0 : ℝ) =>
      (P k ⊗ₘ R k).map (fun w : Ω k × (I × ℍ) =>
        toCompactGHP (originalSphereScaledTrimPointedMeasured (l k w.1).group
          (WP.Geometry.HyperbolicModel.OrbitSurface.projection (l k w.1).group w.2.2)
          (hArea k w.1) a.val a.property)))
    (Subtype.ext he : (⟨s,hs⟩ : Ioi (0 : ℝ)) = ⟨d⁻¹,inv_pos.mpr hd⟩)
  exact hScale.trans (finite_normalized_mark_law_of_resampled_full_area F n hn
    (P k) (tree k) (hTree k) (hTreeLaw k hn) (R k) (hPhysical k))

/-- The original consecutive-size finite marked limit. -/
theorem actual_finite_marked_Y13_of_contour_leaf_inputs
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (Ω : ℕ → Type) [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (P n)] (tree : ∀ n, Ω n → StrictFiniteTree 0)
    (hTree : ∀ n, Measurable (tree n))
    (hTreeLaw : ∀ n > 0, (P n).map (tree n) = strictFiniteBCTreeLaw n)
    (hSource : StrictFiniteBCContourLeafInputs F S Ω P tree hTree) :
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) := ⟨S.toMeasure.prod (volume : Measure I),inferInstance⟩
    Tendsto (fun k : ℕ => finiteMarkedNormalizedCompactLaw F (k+1) (by omega)) atTop
      (𝓝 (V.map (fun w => toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2)))) := by
  intro V
  have h := actual_finite_marked_Y13_of_contour_leaf_inputs_along_sizes
    id tendsto_id F S Ω P tree hTree hTreeLaw hSource
  simpa only [Function.comp_def, id_eq, dite_eq_left (Nat.succ_pos _)] using
    h.comp (tendsto_add_atTop_nat 1)

/-- The indexed BC samples in the original further-subsequence formulation.
Every sample has its specified finite WP size and shares one fixed sphere marginal. -/
def StrictFiniteBCFurtherSubsequenceSources
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths) : Prop :=
  ∀ (sub : ℕ → ℕ), StrictMono sub →
    ∃ (further : ℕ → ℕ), StrictMono further ∧
      ∃ (Ω : ℕ → Type) (mΩ : ∀ n, MeasurableSpace (Ω n)),
        let _ := mΩ
        ∃ (P : ∀ n, Measure (Ω n)) (_hP : ∀ n, IsProbabilityMeasure (P n))
          (tree : ∀ n, Ω n → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n)),
          (∀ n, (P n).map (tree n) = strictFiniteBCTreeLaw (sub (further n) + 1)) ∧
          StrictFiniteBCIndexedContourLeafInputs (fun n => sub (further n) + 1)
            F S Ω P tree hTree

/-- Both finite measured limits in (Y.13) follow from the original
further-subsequence couplings. -/
theorem actual_finite_marked_Y13_of_further_subsequence_sources
    (F : ClassicalFiniteGeometrySource) (S : ProbabilityMeasure LifetimeLabelPaths)
    (hSource : StrictFiniteBCFurtherSubsequenceSources F S) :
    let V : ProbabilityMeasure (LifetimeLabelPaths × I) :=
      ⟨S.toMeasure.prod (volume : Measure I), inferInstance⟩
    let sphere := V.map (fun w =>
      toCompactGHP (originalMeasuredSphereLimitAt cWP actual_cWP_pos w.1 w.2))
    Tendsto (fun n : ℕ => finiteMarkedNormalizedCompactLaw F (n+1) (Nat.succ_pos n)) atTop
      (𝓝 sphere) ∧
    Tendsto (fun n : ℕ => finiteMarkedNormalizedFullGPLaw F (n+1) (Nat.succ_pos n)) atTop
      (𝓝 (sphere.map compactToCompleteFiniteGP)) := by
  intro V sphere
  have hCompact : Tendsto (fun n : ℕ => finiteMarkedNormalizedCompactLaw F (n+1) (Nat.succ_pos n))
      atTop (𝓝 sphere) := by
    by_contra h
    obtain ⟨U, hU, hBad⟩ := not_tendsto_iff_exists_frequently_notMem.mp h
    obtain ⟨sub, hSub, hOutside⟩ := extraction_of_frequently_atTop hBad
    obtain ⟨further, hFurther, Ω, mΩ, hData⟩ := hSource sub hSub
    let _ := mΩ
    obtain ⟨P, hP, tree, hTree, hLaw, hInputs⟩ := hData
    let _ := hP
    have hSize : Tendsto (fun n => sub (further n) + 1) atTop atTop :=
      (tendsto_add_atTop_nat 1).comp (hSub.tendsto_atTop.comp hFurther.tendsto_atTop)
    have hLimit := actual_finite_marked_Y13_of_contour_leaf_inputs_along_sizes
      (fun n => sub (further n) + 1) hSize F S Ω P tree hTree (fun n _ => hLaw n) hInputs
    obtain ⟨n, hn⟩ := (hLimit.eventually_mem hU).exists
    exact hOutside (further n) (by simpa only [dite_eq_left (Nat.succ_pos _)] using hn)
  exact ⟨hCompact, actual_finite_marked_full_gp_law_of_normalized_compact_limit F sphere hCompact⟩

end WP.V5.Brownian.BC.WPQStarClassCoupling
