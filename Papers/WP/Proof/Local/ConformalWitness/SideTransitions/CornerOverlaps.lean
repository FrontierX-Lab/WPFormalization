import Papers.WP.Proof.Local.ConformalWitness.SideTransitions.HeadTail

/-! Actual half-band points arbitrarily close to either original cut point,
in the SAME root-disk image after the exact deck transition. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.SideTransitions

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ChordGerms
open WP.V5.Local.ConformalWitness.RootSectors WP.V5.Local.ConformalWitness.ThinTubes
open WP.Geometry.HyperbolicGaussBonnet

/-- Both sides of a genuine open rectangle approach either of its axial cut
points. All neighborhoods are retained, rather than one existential label. -/
theorem exists_half_corner_point {s t eps : ℝ} (hst : s < t) (heps : 0 < eps)
    (terminal positive : Bool) (G : Set (ℝ × ℝ)) (hG : IsOpen G)
    (hcorner : (if terminal then t else s, (0 : ℝ)) ∈ G) :
    ∃ q : ℝ × ℝ, q ∈ G ∧ q ∈ rectangle s t eps ∧
      (if positive then 0 < q.2 else q.2 < 0) := by
  let J : Set ℝ := if positive then Ioo 0 eps else Ioo (-eps) 0
  have hx : (if terminal then t else s) ∈ closure (Ioo s t) := by
    rw [closure_Ioo hst.ne]
    cases terminal
    · exact ⟨le_rfl, hst.le⟩
    · exact ⟨hst.le, le_rfl⟩
  have hy : (0 : ℝ) ∈ closure J := by
    cases positive
    · change (0 : ℝ) ∈ closure (Ioo (-eps) 0)
      rw [closure_Ioo (neg_neg_of_pos heps).ne]
      exact ⟨(neg_neg_of_pos heps).le, le_rfl⟩
    · change (0 : ℝ) ∈ closure (Ioo 0 eps)
      rw [closure_Ioo heps.ne]
      exact ⟨le_rfl, heps.le⟩
  have hc : (if terminal then t else s, (0 : ℝ)) ∈ closure (Ioo s t ×ˢ J) := by
    rw [closure_prod_eq]
    exact ⟨hx, hy⟩
  obtain ⟨q, hqG, hq⟩ := (mem_closure_iff_nhds.mp hc) G (hG.mem_nhds hcorner)
  refine ⟨q, hqG, ?_, ?_⟩
  · cases positive
    · exact ⟨hq.1, hq.2.1, lt_trans hq.2.2 heps⟩
    · exact ⟨hq.1, lt_trans (neg_neg_of_pos heps) hq.2.1, hq.2.2⟩
  · cases positive
    · exact hq.2.2
    · exact hq.2.1

/-- Genuine overlap of each actual rectangle half with the SAME root disk,
arbitrarily near the indicated original endpoint. The only point-bound
premise is supplied at BOTH ends by exists_actual_head_tail. -/
theorem actual_half_corner_overlap (Gamma : SurfaceGroup) (a : PSL2)
    (hv : radialVector a ≠ 0) (s t : unitInterval) (hst : s < t)
    (eps : ℝ) (heps : 0 < eps)
    (hB : ∀ p ∈ rectangle s t eps,
      planeCoordinates (radialVector a) hv p ∈ ball (0 : ℂ) 1)
    (g : PSL2) (hg : g ∈ Gamma.val.group)
    (r : ℝ) (hrootB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1)
    (terminal positive : Bool)
    (hcut : ‖klein (g • segment a (if terminal then t else s))‖ < r)
    (O : Set (ℝ × ℝ)) (hO : IsOpen O)
    (hcorner : (if terminal then (t : ℝ) else s, (0 : ℝ)) ∈ O) :
    ∃ p : rectangle s t eps, p.val ∈ O ∧
      (if positive then 0 < p.val.2 else p.val.2 < 0) ∧
      projection Gamma (liftRectangle (radialVector a) hv s t eps hB p) ∈
        range (projection Gamma ∘ diskLift r hrootB) := by
  let H : Set ℍ := {z | ‖klein (g • z)‖ < r}
  have hH : IsOpen H := isOpen_Iio.preimage
    ((continuous_klein.comp (isometry_smul ℍ g).continuous).norm)
  have hko : IsOpenMap klein :=
    isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap.comp kleinHomeomorph.isOpenMap
  let E := planeCoordinates (radialVector a) hv
  let G := E ⁻¹' (klein '' H) ∩ O
  have hG : IsOpen G := ((hko H hH).preimage E.continuous).inter hO
  have hc : (if terminal then (t : ℝ) else s, (0 : ℝ)) ∈ G := by
    refine ⟨?_, hcorner⟩
    refine ⟨segment a (if terminal then t else s), hcut, ?_⟩
    rw [klein_segment]
    change ((if terminal then t else s : unitInterval) : ℝ) • radialVector a =
      planeCoordinates (radialVector a) hv (if terminal then (t : ℝ) else s, 0)
    cases terminal <;> exact (planeCoordinates_zero _ _ _).symm
  obtain ⟨q, hqG, hqR, hqside⟩ := exists_half_corner_point
    (show (s : ℝ) < (t : ℝ) from hst) heps terminal positive G hG hc
  let p : rectangle s t eps := ⟨q, hqR⟩
  let L := liftRectangle (radialVector a) hv s t eps hB
  have hLK : klein (L p) = E q := liftRectangle_klein _ _ _ _ _ _ _
  obtain ⟨z, hz, hzq⟩ := hqG.1
  have he : z = L p := klein_injective (hzq.trans hLK.symm)
  have hnorm : ‖klein (g • L p)‖ < r := he ▸ hz
  have hmem := projection_mem_disk_image Gamma r hrootB (g • L p) hnorm
  have hp := projection_smul Gamma ⟨g, hg⟩ (L p)
  change projection Gamma (g • L p) = projection Gamma (L p) at hp
  refine ⟨p, hqG.2, hqside, ?_⟩
  rw [← hp]
  exact hmem


/-- Normal actual geometric inputs supply ALL the corner overlap hypotheses
internally on one chosen actual rectangle. No overlap/genus/rotation field is
an input; the SAME disk, edge, old inverse parameter and full fibers are used. -/
theorem exists_actual_edge_corner_overlaps (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (i : Fin 2)
    (r : ℝ) (hr : 0 < r) (hrootB : ball (0 : ℂ) r ⊆ ball (0 : ℂ) 1)
    (U : Set (OrbitSurface Gamma)) (hU : IsOpen U)
    (hNU : (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ⊆ U) :
    ∃ s t : unitInterval, 0 < s ∧ s < t ∧ t < 1 ∧
      ∃ hv : radialVector (a i) ≠ 0, ∃ eps : ℝ, 0 < eps ∧
      ∃ hB : ∀ p ∈ rectangle s t eps,
        planeCoordinates (radialVector (a i)) hv p ∈ ball (0 : ℂ) 1,
      let L := liftRectangle (radialVector (a i)) hv s t eps hB
      let F := projection Gamma ∘ L
      IsOpenEmbedding F ∧ range F ⊆ U ∧
        IsPathConnected (F '' {p | 0 < p.val.2}) ∧
        IsPathConnected (F '' {p | p.val.2 < 0}) ∧
        (∀ p, F p ∈ (⋃ j : Fin 2, range (projectedSegment Gamma (a j))) ↔ p.val.2 = 0) ∧
        (∀ u, u ≤ s → projectedSegment Gamma (a i) u ∈
          range (projection Gamma ∘ diskLift r hrootB)) ∧
        (∀ u, t ≤ u → projectedSegment Gamma (a i) u ∈
          range (projection Gamma ∘ diskLift r hrootB)) ∧
        ∀ (terminal positive : Bool) (O : Set (ℝ × ℝ)), IsOpen O →
          (if terminal then (t : ℝ) else s, (0 : ℝ)) ∈ O →
          ∃ p : rectangle s t eps, p.val ∈ O ∧
            (if positive then 0 < p.val.2 else p.val.2 < 0) ∧
            F p ∈ range (projection Gamma ∘ diskLift r hrootB) := by
  obtain ⟨theta, _, _, _, _, s, t, hs, hst, ht, hhead, htail, _, hsNorm, _, htNorm⟩ :=
    exists_actual_head_tail Gamma (a i) (ha i) (hf i) r hr hrootB
  obtain ⟨hv, eps, heps, hB, hF, hFU, _, hgraph, hpos, hneg, _⟩ :=
    exists_actual_edge_rectangle Gamma a hf hcross i s t hs hst ht U hU hNU
  refine ⟨s, t, hs, hst, ht, hv, eps, heps, hB, hF, hFU, hpos, hneg, hgraph, hhead, htail, ?_⟩
  intro terminal positive O hO hcorner
  let g : PSL2 := if terminal then (a i)⁻¹ else 1
  have hg : g ∈ Gamma.val.group := by
    cases terminal
    · exact Gamma.val.group.one_mem
    · exact Gamma.val.group.inv_mem (ha i)
  have hcut : ‖klein (g • segment (a i) (if terminal then t else s))‖ < r := by
    cases terminal
    · simpa only [g, Bool.false_eq_true, ite_false, one_smul] using hsNorm
    · exact htNorm
  exact actual_half_corner_overlap Gamma (a i) hv s t hst eps heps hB g hg r hrootB
    terminal positive hcut O hO hcorner

end WP.V5.Local.ConformalWitness.SideTransitions
