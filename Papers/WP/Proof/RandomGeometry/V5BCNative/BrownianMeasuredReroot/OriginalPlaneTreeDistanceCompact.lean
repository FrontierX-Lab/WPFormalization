import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeDistanceInterpolation

/-! Compactness of the original distance-coordinate family over any compact
family of continuous spatial labels. Small tree sizes form a finite prefix. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

private abbrev Path := C(I, ℝ)
private abbrev Distances := C(I × I, ℝ)

variable {m : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m)
local notation "Z" => planeLabelPath hm (scale m) q
local notation "L" => FiniteLabelledContour.contour (originalPlaneLabelledTreeContour hm q)

private theorem ordered_oscillation (s t : I) (hst : s ≤ t) :
    ∃ u ∈ uIcc s t, slotDistance hm q s t ≤
      dist ((Z) s) ((Z) u) + dist ((Z) t) ((Z) u) + 6 * scale m := by
  let i := (slot m s).val
  let j := (slot m t).val
  let z (k : ℕ) := (L).label ((L).corner k)
  have hij : i ≤ j := slot_mono m hst
  obtain ⟨l, hl, he⟩ := Finset.exists_min_image (Finset.Icc i j) z
    ⟨i, Finset.mem_Icc.mpr ⟨le_rfl, hij⟩⟩
  obtain ⟨hil, hlj⟩ := Finset.mem_Icc.mp hl
  obtain ⟨u, hu, heq⟩ := slot_attained hm s t ⟨l, hlj.trans_lt (slot m t).isLt⟩ hil hlj hst
  refine ⟨u, Icc_subset_uIcc hu, ?_⟩
  have h := (L).scaled_dist_arc i j hij (scale m) (scale m * z l) (scale_pos m).le (by
    intro k hik hkj
    exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (he k (Finset.mem_Icc.mpr ⟨hik, hkj⟩)))
      (scale_pos _).le)
  have h₁ := (abs_le.mp (slot_label_error hm q s)).1
  have h₂ := (abs_le.mp (slot_label_error hm q t)).1
  have h₃ := (abs_le.mp (slot_label_error hm q u)).2
  rw [heq] at h₃
  dsimp only [i, j, z] at h
  rw [Real.dist_eq, Real.dist_eq]
  unfold slotDistance
  linarith only [h, h₁, h₂, h₃, le_abs_self ((Z) s - (Z) u), le_abs_self ((Z) t - (Z) u)]

theorem distancePath_oscillation (s t : I) :
    ∃ u ∈ uIcc s t, distancePath hm q (s, t) ≤
      dist ((Z) s) ((Z) u) + dist ((Z) t) ((Z) u) + 12 * scale m := by
  have h := distancePath_error hm q s t
  rw [Real.dist_eq, abs_le] at h
  rcases le_total s t with hs | ht
  · obtain ⟨u, hu, he⟩ := ordered_oscillation hm q s t hs
    exact ⟨u, hu, by linarith only [he, h.2]⟩
  obtain ⟨u, hu, he⟩ := ordered_oscillation hm q t s ht
  rw [slotDistance_comm] at he
  rw [uIcc_comm]
  exact ⟨u, hu, by linarith only [he, h.2]⟩

private theorem compact_modulus {X : Type} [MetricSpace X] [CompactSpace X] {K : Set C(X, ℝ)}
    (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ → ∀ z ∈ K, dist (z x) (z y) < ε := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (p : K × X) := p.1.val p.2
  have hf : Continuous f := by unfold f; fun_prop
  have hu := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  refine ⟨δ, hδ, fun x y h z hz => ?_⟩
  exact he (a := (⟨z, hz⟩, x)) (b := (⟨z, hz⟩, y)) (by rw [dist_prod_same_left]; exact h)

def overLabels (K : Set Path) : Set Distances :=
  {d | ∃ (n : ℕ) (q : PlaneLabelledTree (n + 1)),
    planeLabelPath (Nat.succ_pos n) (scale (n + 1)) q ∈ K ∧
    d = distancePath (Nat.succ_pos n) q}

private theorem overLabels_equicontinuous {K : Set Path} (hK : IsCompact K) :
    Equicontinuous (fun d : overLabels K => fun p : I × I => d.val p) := by
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (markScale_shift_tendsto.eventually
    (gt_mem_nhds (show (0 : ℝ) < ε / 48 by positivity)))
  let B := ⋃ n ∈ Iio N, range (distancePath (Nat.succ_pos n))
  have hB : B.Finite := (finite_Iio N).biUnion (fun _ _ => finite_range _)
  obtain ⟨η, hη, hsmall⟩ := compact_modulus hB.isCompact ε hε
  obtain ⟨δ, hδ, hlarge⟩ := compact_modulus hK (ε / 8) (by positivity)
  refine ⟨min η δ, lt_min hη hδ, ?_⟩
  rintro ⟨s, t⟩ ⟨u, v⟩ h ⟨d, n, q, hz, rfl⟩
  rcases lt_or_ge n N with hn | hn
  · exact hsmall _ _ (lt_min_iff.mp h).1 _ (mem_iUnion.mpr ⟨n, mem_iUnion.mpr
      ⟨hn, mem_range_self q⟩⟩)
  have ha : scale (n + 1) < ε / 48 := hN n hn
  have hl (x y : I) (hxy : dist x y < δ) :
      distancePath (Nat.succ_pos n) q (x, y) < ε / 2 := by
    obtain ⟨w, hw, hw'⟩ := distancePath_oscillation (Nat.succ_pos n) q x y
    have h₁ : dist x w ≤ dist x y := Real.dist_left_le_of_mem_uIcc
      (show w.val ∈ uIcc x.val y.val from hw)
    have h₂ : dist w y ≤ dist x y := Real.dist_right_le_of_mem_uIcc
      (show w.val ∈ uIcc x.val y.val from hw)
    have h₃ := hlarge x w (h₁.trans_lt hxy) _ hz
    have h₄ := hlarge y w ((dist_comm _ _).trans_le h₂ |>.trans_lt hxy) _ hz
    linarith only [ha, hw', h₃, h₄]
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp (lt_min_iff.mp h).2
  exact (distancePath_gap (Nat.succ_pos n) q s t u v).trans_lt
    ((add_lt_add (hl s u h₁) (hl t v h₂)).trans_eq (add_halves ε))

theorem compact_overLabels {K : Set Path} (hK : IsCompact K) :
    IsCompact (closure (overLabels K)) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hf : Continuous (fun p : K × I => p.1.val p.2) := by fun_prop
  obtain ⟨B, hB⟩ := Metric.isBounded_range_iff.mp (isCompact_range hf).isBounded
  obtain ⟨A, hA⟩ := markScale_shift_tendsto.isCompact_insert_range.bddAbove
  let S := {K : Set (I × I) | IsCompact K}
  have hS : ⋃₀ S = univ := eq_univ_of_forall fun p =>
    mem_sUnion.mpr ⟨{p}, isCompact_singleton, mem_singleton _⟩
  let : T2Space (UniformOnFun (I × I) ℝ S) := UniformOnFun.t2Space_of_covering hS
  let F (f : Distances) (p : I × I) := f p
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := F)
    (𝔖 := S) (fun _ h => h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
  · exact fun _ _ => (overLabels_equicontinuous hK).equicontinuousOn _
  rintro _ _ ⟨s, t⟩ _
  refine ⟨Icc 0 (B + B + 12 * A), isCompact_Icc, ?_⟩
  rintro _ ⟨n, q, hz, rfl⟩
  obtain ⟨u, _, hu⟩ := distancePath_oscillation (Nat.succ_pos n) q s t
  let z : K := ⟨_, hz⟩
  have hn : scale (n + 1) ≤ A := hA (Or.inr (mem_range_self n))
  exact ⟨distancePath_nonneg _ _ s t, hu.trans (add_le_add (add_le_add
    (hB (z, s) (z, u)) (hB (z, t) (z, u))) (by gcongr))⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
