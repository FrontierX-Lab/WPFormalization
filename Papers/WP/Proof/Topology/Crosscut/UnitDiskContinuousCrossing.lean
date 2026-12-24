import Papers.WP.Proof.Topology.Crosscut.UnitDiskCrossing
import Vendor.PlanarJordan.Schoenflies.AccessibleJoin

noncomputable section
open Set Metric Schoenflies

namespace WP.Topology.DiskCrosscut

local notation "e" => WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph

/-- A disk endpoint approached inside a component has a straight access segment
in that component if the endpoint misses the compact obstruction. -/
private theorem polyAccessible_of_disk_approach (D : Set Plane) (hD : IsClosed D)
    {p w : Plane} (hp : p ∈ sphere (0 : Plane) 1) (hpD : p ∉ D)
    (hpcl : p ∈ closure (connectedComponentIn (ball (0 : Plane) 1 \ D) w)) :
    PolyAccessible (connectedComponentIn (ball (0 : Plane) 1 \ D) w) p := by
  let U := ball (0 : Plane) 1 \ D
  let V := connectedComponentIn U w
  obtain ⟨ε, hε, havoid⟩ := Metric.isOpen_iff.mp hD.isOpen_compl p hpD
  obtain ⟨z, hzV, hpz⟩ := Metric.mem_closure_iff.mp hpcl ε hε
  have hzU := connectedComponentIn_subset U w hzV
  have hzcap : z ∈ ball p ε ∩ ball (0 : Plane) 1 :=
    ⟨by simpa only [mem_ball, dist_comm] using hpz, hzU.1⟩
  have hcap : ball p ε ∩ ball (0 : Plane) 1 ⊆ V := by
    rw [show V = connectedComponentIn U z from connectedComponentIn_eq hzV]
    exact ((convex_ball p ε).inter (convex_ball 0 1)).isPreconnected
      |>.subset_connectedComponentIn hzcap (fun y hy => ⟨hy.2, havoid hy.1⟩)
  refine PolyAccessible.of_openSegment hzV (fun y hy => hcap ⟨?_, ?_⟩)
  · exact (convex_ball p ε).openSegment_subset (mem_ball_self hε) hzcap.1 hy
  · have hp' : p ∈ closedBall (0 : Plane) 1 := sphere_subset_closedBall hp
    have hz' : z ∈ closedBall (0 : Plane) 1 := ball_subset_closedBall hzcap.2
    have hpz' : p ≠ z := fun h => (mem_ball.mp (h ▸ hzcap.2)).ne (mem_sphere.mp hp)
    have hy' := (strictConvex_closedBall ℝ (0 : Plane) (1 : ℝ)).openSegment_subset hp' hz' hpz' hy
    simpa only [interior_closedBall (0 : Plane) (show (1 : ℝ) ≠ 0 by norm_num)] using hy'

/-- Alternating paths through the open disk intersect in their interiors.
A simple replacement is chosen only inside the complement of the other path,
so neither of the two given paths needs to be injective. -/
theorem unitDisk_continuous_crossing (a b : C(unitInterval, ℂ))
    (ha0 : a 0 = -1) (ha1 : a 1 = 1)
    (haint : ∀ t ∈ Ioo (0 : unitInterval) 1, ‖a t‖ < 1)
    (hbint : ∀ t ∈ Ioo (0 : unitInterval) 1, ‖b t‖ < 1)
    (hb0 : ‖b 0‖ = 1) (hb1 : ‖b 1‖ = 1)
    (hopposite : (b 0).im * (b 1).im < 0) :
    ∃ s ∈ Ioo (0 : unitInterval) 1, ∃ t ∈ Ioo (0 : unitInterval) 1, a s = b t := by
  by_contra hcross
  let D := range (planePath b)
  let U := ball (0 : Plane) 1 \ D
  let R := planePath a '' Ioo (0 : unitInterval) 1
  have hD : IsClosed D := (isCompact_range (planePath b).continuous).isClosed
  have hR : R ⊆ U := by
    rintro z ⟨s, hs, rfl⟩
    refine ⟨?_, ?_⟩
    · simpa only [mem_ball, dist_zero_right, planePath_apply, complexPlane_norm]
        using haint s hs
    · rintro ⟨t, ht⟩
      have hab := (e).injective ht
      have ht0 : t ≠ 0 := by
        rintro rfl
        rw [hab] at hb0
        exact (haint s hs).ne hb0
      have ht1 : t ≠ 1 := by
        rintro rfl
        rw [hab] at hb1
        exact (haint s hs).ne hb1
      exact hcross ⟨s, hs, t, unitInterval_interior_of_ne_endpoints ht0 ht1, hab.symm⟩
  obtain ⟨t, ht⟩ := nonempty_Ioo.mpr (show (0 : unitInterval) < 1 from zero_lt_one)
  let w := planePath a t
  let V := connectedComponentIn U w
  have hRV : R ⊆ V := (isPreconnected_Ioo.image _ (planePath a).continuous.continuousOn)
    |>.subset_connectedComponentIn (mem_image_of_mem _ ht) hR
  have hendpt (i : unitInterval) : planePath a i ∈ closure V := by
    apply closure_mono hRV
    apply mem_closure_image (planePath a).continuous.continuousAt
    rw [closure_Ioo (show (0 : unitInterval) ≠ 1 from zero_ne_one)]
    exact ⟨i.property.1, i.property.2⟩
  have hsphere (j : unitInterval) (hj : ‖a j‖ = 1) :
      planePath a j ∈ sphere (0 : Plane) 1 := by
    simpa only [mem_sphere, dist_zero_right, planePath_apply, complexPlane_norm] using hj
  have hmiss (j : unitInterval) (hj : ‖a j‖ = 1) (hi : (a j).im = 0) :
      planePath a j ∉ D := by
    rintro ⟨s, hs⟩
    have hab := (e).injective hs
    by_cases hs0 : s = 0
    · subst s
      rw [hab, hi, zero_mul] at hopposite
      exact (lt_irrefl _ hopposite)
    by_cases hs1 : s = 1
    · subst s
      rw [hab, hi, mul_zero] at hopposite
      exact (lt_irrefl _ hopposite)
    rw [← hab] at hj
    exact (hbint s (unitInterval_interior_of_ne_endpoints hs0 hs1)).ne hj
  have hnorm0 : ‖a 0‖ = 1 := by simp [ha0]
  have hnorm1 : ‖a 1‖ = 1 := by simp [ha1]
  have hacc0 := polyAccessible_of_disk_approach D hD (hsphere 0 hnorm0)
    (hmiss 0 hnorm0 (by simp [ha0])) (hendpt 0)
  have hacc1 := polyAccessible_of_disk_approach D hD (hsphere 1 hnorm1)
    (hmiss 1 hnorm1 (by simp [ha1])) (hendpt 1)
  obtain ⟨P, -, ⟨f, hfcont, hfinj, hfP, hf0, hf1⟩, hPV⟩ :=
    exists_simple_arc_of_polyAccessible
      (Plane.isOpen_connectedComponentIn (isOpen_ball.sdiff hD))
      isPreconnected_connectedComponentIn
      (show planePath a 0 ≠ planePath a 1 by
        intro heq
        have hr := congrArg Complex.re ((e).injective heq)
        norm_num [ha0, ha1] at hr) hacc0 hacc1
  let c : C(unitInterval, ℂ) := ⟨fun s => (e).symm (f s),
    (e).symm.continuous.comp (continuousOn_iff_continuous_domRestrict.mp hfcont)⟩
  have hc0 : c 0 = -1 := by simpa [c, hf0] using ha0
  have hc1 : c 1 = 1 := by simpa [c, hf1] using ha1
  have hci : Function.Injective c := by
    intro s t heq
    exact Subtype.ext (hfinj s.property t.property ((e).symm.injective heq))
  have hfV (s : unitInterval) (hs : s ∈ Ioo (0 : unitInterval) 1) : f s ∈ V := by
    apply hPV
    refine ⟨?_, ?_⟩
    · rw [← hfP]
      exact mem_image_of_mem _ s.property
    · rintro (heq | heq)
      · exact hs.1.ne' (Subtype.ext (hfinj s.property (show (0 : ℝ) ∈ unitInterval from ⟨le_rfl, zero_le_one⟩)
          (heq.trans hf0.symm)))
      · exact hs.2.ne (Subtype.ext (hfinj s.property (show (1 : ℝ) ∈ unitInterval from ⟨zero_le_one, le_rfl⟩)
          (heq.trans hf1.symm)))
  have hcint (s : unitInterval) (hs : s ∈ Ioo (0 : unitInterval) 1) : ‖c s‖ < 1 := by
    have hsU := connectedComponentIn_subset U w (hfV s hs)
    have hf := mem_ball.mp hsU.1
    rw [dist_zero_right] at hf
    rw [← complexPlane_norm, show e (c s) = f s from (e).apply_symm_apply (f s)]
    exact hf
  obtain ⟨s, hs, t, -, heq⟩ :=
    unitDisk_crossing c b hci hc0 hc1 hcint hbint hb0 hb1 hopposite
  have hsU := connectedComponentIn_subset U w (hfV s hs)
  exact hsU.2 ⟨t, by
    rw [← show e (c s) = f s from (e).apply_symm_apply (f s), heq]
    rfl⟩

end WP.Topology.DiskCrosscut
