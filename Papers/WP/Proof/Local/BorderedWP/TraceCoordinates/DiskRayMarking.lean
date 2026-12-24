import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.DiskRayCrosscuts
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! An actual disk marking transports the separation of four ideal approach rays. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set Metric Filter Function
open scoped Topology unitInterval

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.Geometry.EuclideanConvexFan WP.Topology.DiskCrosscut

abbrev OpenRayDisk := ball (0 : ℂ) 1

open Classical in
def diskMarkingPoint (e : OpenRayDisk ≃ₜ OpenRayDisk) (z : ℂ) : ℂ :=
  if hz : z ∈ OpenRayDisk then (e ⟨z,hz⟩).val else z

private theorem diskMarkingPoint_on (e : OpenRayDisk ≃ₜ OpenRayDisk) {z : ℂ} (hz : ‖z‖ < 1) :
    diskMarkingPoint e z = (e ⟨z,mem_ball_zero_iff.mpr hz⟩).val := by
  rw [diskMarkingPoint, dif_pos (mem_ball_zero_iff.mpr hz)]

private theorem diskMarkingPoint_norm (e : OpenRayDisk ≃ₜ OpenRayDisk) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖diskMarkingPoint e z‖ < 1 := by
  rw [diskMarkingPoint_on e hz]
  exact mem_ball_zero_iff.mp (e _).property

private theorem diskMarkingPoint_eq_iff (e : OpenRayDisk ≃ₜ OpenRayDisk)
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    diskMarkingPoint e x = diskMarkingPoint e y ↔ x = y := by
  constructor
  · rw [diskMarkingPoint_on e hx, diskMarkingPoint_on e hy]
    intro h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))
  · exact congrArg _

private def markedPath (e : OpenRayDisk ≃ₜ OpenRayDisk)
    {x y : ℂ} (γ : Path x y) (hγ : ∀ t, ‖γ t‖ < 1) :
    Path (diskMarkingPoint e x) (diskMarkingPoint e y) := by
  let γ' (t : unitInterval) : OpenRayDisk := ⟨γ t,mem_ball_zero_iff.mpr (hγ t)⟩
  have hC : Continuous (fun t => (e (γ' t)).val) :=
    continuous_subtype_val.comp (e.continuous.comp (γ.continuous.subtype_mk _))
  have hE (t : unitInterval) : (e (γ' t)).val = diskMarkingPoint e (γ t) :=
    (diskMarkingPoint_on e (hγ t)).symm
  exact ⟨⟨fun t => diskMarkingPoint e (γ t), hC.congr hE⟩,
    congrArg (diskMarkingPoint e) γ.source, congrArg (diskMarkingPoint e) γ.target⟩

private theorem joinDiskRays_compare {a x y b a' x' y' b' : ℂ}
    (e : OpenRayDisk ≃ₜ OpenRayDisk)
    (α : Path x a) (γ : Path x y) (β : Path y b)
    (α' : Path x' a') (γ' : Path x' y') (β' : Path y' b')
    (hα : ∀ t ≠ 1, α' t = diskMarkingPoint e (α t))
    (hγ : ∀ t, γ' t = diskMarkingPoint e (γ t))
    (hβ : ∀ t ≠ 1, β' t = diskMarkingPoint e (β t))
    (t : unitInterval) (ht : t ∈ Ioo (0 : unitInterval) 1) :
    joinDiskRays α' γ' β' t = diskMarkingPoint e (joinDiskRays α γ β t) := by
  simp only [joinDiskRays, Path.trans_apply]
  split_ifs with h hh
  · simp only [Path.symm_apply]
    apply hα
    intro he
    have ht0 : (0 : ℝ) < t.val := ht.1
    have hv := congrArg Subtype.val he
    change 1 - 2 * (2 * t.val) = 1 at hv
    linarith
  · exact hγ _
  · apply hβ
    intro he
    have ht1 : t.val < (1 : ℝ) := ht.2
    have hv := congrArg Subtype.val he
    change 2 * t.val - 1 = 1 at hv
    linarith

private theorem radius_separates_finite_points (p : Fin 4 → ℂ) (hp : Injective p) :
    ∃ δ > (0 : ℝ), ∀ i j, i ≠ j → 2 * δ ≤ dist (p i) (p j) := by
  let S : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun ij => ij.1 ≠ ij.2
  have hS : S.Nonempty := ⟨(0,1),by simp [S]⟩
  let D := S.inf' hS fun ij => dist (p ij.1) (p ij.2)
  have hD : 0 < D := by
    change 0 < S.inf' hS _
    rw [Finset.lt_inf'_iff]
    intro ij hij
    exact dist_pos.mpr fun he => (Finset.mem_filter.mp hij).2 (hp he)
  refine ⟨D/2,by linarith,?_⟩
  intro i j hij
  have hM : (i,j) ∈ S := by simp [S,hij]
  have he := Finset.inf'_le (fun ij : Fin 4 × Fin 4 => dist (p ij.1) (p ij.2)) hM
  change D ≤ dist (p i) (p j) at he
  linarith

/-- Same-side source rays cannot become alternating under their matched disk marking. -/
theorem marked_disk_rays_not_alternating
    (e : OpenRayDisk ≃ₜ OpenRayDisk)
    (g G : Fin 4 → C(ℝ,ℂ)) (p q : Fin 4 → ℂ)
    (hp : ∀ i, ‖p i‖ = 1) (hq : ∀ i, ‖q i‖ = 1) (hpInj : Injective p)
    (hG : ∀ i, Tendsto (g i) atTop (𝓝 (p i)))
    (hTarget : ∀ i, Tendsto (G i) atTop (𝓝 (q i)))
    (hNorm : ∀ i t, ‖g i t‖ < 1)
    (hMatch : ∀ i t, G i t = diskMarkingPoint e (g i t))
    (hSide : 0 < orient (p 0) (p 1) (p 2) * orient (p 0) (p 1) (p 3))
    (hq0 : q 0 = -1) (hq1 : q 1 = 1) :
    ¬ (q 2).im * (q 3).im < 0 := by
  intro hAlt
  have hO : IsOpen {w : Fin 4 → ℂ | 0 < orient (w 0) (w 1) (w 2) * orient (w 0) (w 1) (w 3)} := by
    apply isOpen_lt continuous_const
    unfold orient cross
    fun_prop
  obtain ⟨ε,hε,hεS⟩ := Metric.isOpen_iff.mp hO p hSide
  obtain ⟨δ,hδ,hD⟩ := radius_separates_finite_points p hpInj
  let η := min ε δ
  have hη : 0 < η := lt_min hε hδ
  have hClose (i : Fin 4) : ∃ T, ∀ t ≥ T, dist (g i t) (p i) < η :=
    eventually_atTop.mp (Metric.tendsto_nhds.mp (hG i) η hη)
  choose T hT using hClose
  let m := Finset.univ.sup' Finset.univ_nonempty fun i => ‖g i (T i)‖
  have hm : m < 1 := (Finset.sup'_lt_iff _).mpr (fun i _ => hNorm i (T i))
  let r := (m + 1)/2
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hStart (i : Fin 4) : ‖g i (T i)‖ < r := by
    have he := Finset.le_sup' (fun i => ‖g i (T i)‖) (Finset.mem_univ i)
    change ‖g i (T i)‖ ≤ m at he
    dsimp [r]
    linarith
  have hr₀ : 0 < r := (norm_nonneg (g 0 (T 0))).trans_lt (hStart 0)
  choose u hu hz hOut using fun i => exists_last_disk_ray_level (g i) (p i) (hp i) (hG i) (T i) r (hStart i) hr₁
  let z (i : Fin 4) := g i (u i)
  let z' (i : Fin 4) := G i (u i)
  let tail (i : Fin 4) : Path (z i) (p i) :=
    ⟨compactifiedDiskRay (g i) (p i) (u i) (hG i),
      compactifiedDiskRay_zero _ _ _ _, compactifiedDiskRay_one _ _ _ _⟩
  let tail' (i : Fin 4) : Path (z' i) (q i) :=
    ⟨compactifiedDiskRay (G i) (q i) (u i) (hTarget i),
      compactifiedDiskRay_zero _ _ _ _, compactifiedDiskRay_one _ _ _ _⟩
  have hTailBefore (i : Fin 4) (t : unitInterval) (ht : t ≠ 1) :
      ∃ s ≥ u i, tail i t = g i s ∧ tail' i t = G i s :=
    compactifiedDiskRay_compare_before_one (g i) (G i) (p i) (q i) (u i) (hG i) (hTarget i) t ht
  have hTailNorm (i : Fin 4) (t : unitInterval) (ht : t ≠ 1) : ‖tail i t‖ < 1 := by
    obtain ⟨s,_,hs,_⟩ := hTailBefore i t ht
    rw [hs]
    exact hNorm i s
  have hTailNorm' (i : Fin 4) (t : unitInterval) (ht : t ≠ 1) : ‖tail' i t‖ < 1 := by
    obtain ⟨s,_,_,hs⟩ := hTailBefore i t ht
    rw [hs,hMatch]
    exact diskMarkingPoint_norm e (hNorm i s)
  have hTailCompare (i : Fin 4) (t : unitInterval) (ht : t ≠ 1) :
      tail' i t = diskMarkingPoint e (tail i t) := by
    obtain ⟨s,_,hs,hs'⟩ := hTailBefore i t ht
    rw [hs, hs', hMatch]
  have hTailOut (i : Fin 4) (t : unitInterval) : r ≤ ‖tail i t‖ := by
    by_cases h : t = 1
    · rw [h, (tail i).target, hp]
      exact hr₁.le
    · obtain ⟨s,hs,ht,_⟩ := hTailBefore i t h
      rw [ht]
      rcases hs.eq_or_lt with rfl | ho
      · exact (hz i).ge
      · exact (hOut i s ho).le
  have hTailBall (i : Fin 4) (t : unitInterval) : dist (tail i t) (p i) < η := by
    by_cases h : t = 1
    · rw [h, (tail i).target, dist_self]
      exact hη
    · obtain ⟨s,hs,ht,_⟩ := hTailBefore i t h
      rw [ht]
      exact hT i s ((hu i).trans hs)
  have hTailDis : Pairwise (fun i j => Disjoint (range (tail i)) (range (tail j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,he⟩
    have hDi := hTailBall i s
    have hDj := hTailBall j t
    rw [he] at hDj
    have htri := dist_triangle (p i) (tail i s) (p j)
    rw [dist_comm (p i) (tail i s)] at htri
    have hδi : η ≤ δ := min_le_right ε δ
    linarith only [hD i j hij,hDi,hDj,htri,hδi]
  have hZdis : 0 < orient (z 0) (z 1) (z 2) * orient (z 0) (z 1) (z 3) := by
    apply hεS
    apply (dist_pi_lt_iff hε).mpr
    intro i
    exact (hT i (u i) (hu i)).trans_le (min_le_left ε δ)
  have hChordNorm (i j : Fin 4) (t : unitInterval) : ‖diskChordPath (z i) (z j) t‖ < 1 := by
    have he := (convex_closedBall (0 : ℂ) r).segment_subset
      (mem_closedBall_zero_iff.mpr (hz i).le) (mem_closedBall_zero_iff.mpr (hz j).le)
    have hw := he ((diskChordPath_range (z i) (z j)) ▸ mem_range_self t)
    exact (mem_closedBall_zero_iff.mp hw).trans_lt hr₁
  let chord' (i j : Fin 4) : Path (z' i) (z' j) :=
    (markedPath e (diskChordPath (z i) (z j)) (hChordNorm i j)).cast (hMatch i (u i)) (hMatch j (u j))
  let A := joinDiskRays (tail 0) (diskChordPath (z 0) (z 1)) (tail 1)
  let B := joinDiskRays (tail 2) (diskChordPath (z 2) (z 3)) (tail 3)
  let A' := joinDiskRays (tail' 0) (chord' 0 1) (tail' 1)
  let B' := joinDiskRays (tail' 2) (chord' 2 3) (tail' 3)
  have hChordEq (i j : Fin 4) (t : unitInterval) :
      chord' i j t = diskMarkingPoint e (diskChordPath (z i) (z j) t) := rfl
  have hChordNorm' (i j : Fin 4) (t : unitInterval) : ‖chord' i j t‖ < 1 := by
    rw [hChordEq]
    exact diskMarkingPoint_norm e (hChordNorm i j t)
  have hDis : Disjoint (range A) (range B) :=
    paired_joinDiskRays_disjoint hr₀ p z tail hz hTailDis hTailOut hZdis
  obtain ⟨s,hs,t,ht,hEq⟩ := unitDisk_continuous_crossing A'.toContinuousMap B'.toContinuousMap
    (A'.source.trans hq0) (A'.target.trans hq1)
    (joinDiskRays_interior _ _ _ (hTailNorm' 0) (hChordNorm' 0 1) (hTailNorm' 1))
    (joinDiskRays_interior _ _ _ (hTailNorm' 2) (hChordNorm' 2 3) (hTailNorm' 3))
    (by change ‖B' 0‖ = 1; rw [B'.source, hq])
    (by change ‖B' 1‖ = 1; rw [B'.target, hq])
    (by change (B' 0).im * (B' 1).im < 0; rwa [B'.source,B'.target])
  have hAs : A' s = diskMarkingPoint e (A s) :=
    joinDiskRays_compare e _ _ _ _ _ _ (hTailCompare 0) (hChordEq 0 1) (hTailCompare 1) s hs
  have hBt : B' t = diskMarkingPoint e (B t) :=
    joinDiskRays_compare e _ _ _ _ _ _ (hTailCompare 2) (hChordEq 2 3) (hTailCompare 3) t ht
  have hAB : A s = B t := (diskMarkingPoint_eq_iff e
    (joinDiskRays_interior _ _ _ (hTailNorm 0) (hChordNorm 0 1) (hTailNorm 1) s hs)
    (joinDiskRays_interior _ _ _ (hTailNorm 2) (hChordNorm 2 3) (hTailNorm 3) t ht)).mp
    (hAs.symm.trans (hEq.trans hBt))
  exact Set.disjoint_left.mp hDis (mem_range_self s) ⟨t,hAB.symm⟩

#print axioms marked_disk_rays_not_alternating

end WP.V5.Local.BorderedWP.TraceCoordinates
