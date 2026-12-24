import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPointedContourDualDescent
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Pigeonhole

/-! All dual crossings of the actual re-pointed tree successor map
reach the unique cycle around the new distinguished vertex. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour

universe u
variable {V : Type u} {n : ℕ} (c : FiniteLabelledContour V n) (p : c.OppositeCornerPairing)
variable (r : Option V)

local notation "D" => Dart n
local notation "R" => c.vertexRotation p
local notation "G" => c.contour.successorGraph
local notation "DD" => RepointedDescendingDart c r

theorem repointed_successorGraph_connected : (G).Connected := by
  have hr (x : Option V) : (G).Reachable x none := by
    cases x with
    | none => exact SimpleGraph.Reachable.refl _
    | some v =>
      apply SimpleGraph.Reachable.of_dist_ne_zero
      intro h
      have hDist := c.contour.successorGraph_dist_point v
      have hMin := c.contour.minimum_le v
      rw [h,Nat.cast_zero] at hDist
      omega
  exact ⟨fun x y => (hr x).trans (hr y).symm⟩

/-- A shortest walk toward the new point gives a true decreasing dart
starting at any other vertex. -/
theorem repointedDescendingDart_covers (x : Option V) (hx : x ≠ r) :
    ∃ d : DD, c.dartVertex d.val = x := by
  obtain ⟨w,hw⟩ := (repointed_successorGraph_connected c).exists_walk_length_eq_dist x r
  cases w with
  | nil => exact False.elim (hx rfl)
  | @cons x y r h w =>
    have hOne := SimpleGraph.dist_eq_one_iff_adj.mpr h
    have hTail := SimpleGraph.dist_le w
    have hTri := (repointed_successorGraph_connected c).dist_triangle (u := x) (v := y) (w := r)
    rw [hOne] at hTri
    have hDesc : (G).dist y r + 1 = (G).dist x r := by
      rw [SimpleGraph.Walk.length_cons] at hw
      omega
    obtain ⟨d,hd,he⟩ := (c.adjacent_iff_exists_dart _ _).mp h
    exact ⟨⟨d,by simpa only [repointedDescends,hd,he] using hDesc⟩,hd⟩

private theorem flip_not_descending (d : DD) : ¬ c.repointedDescends r (dartFlip d.val) := by
  intro h
  have hd := d.property
  unfold repointedDescends at h hd
  rw [show dartFlip (dartFlip d.val) = d.val from (dartFlip : Equiv.Perm D).left_inv d.val] at h
  omega

private theorem dual_low_mono (d : DD) (k : ℕ) :
    dualLow c r
        (((dualNext c p r)^[k]) d) ≤
      dualLow c r d := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (dualNext_low_and_rotation c p r _).1.trans ih

private theorem dual_iterates_follow_rotation (d : DD)
    (hEq : ∀ k, dualLow c r
      (((dualNext c p r)^[k]) d) =
        dualLow c r d) (k : ℕ) :
    dartFlip ((((dualNext c p r)^[k]) d).val) =
      ((((R).symm : D → D)^[k]) (dartFlip d.val)) := by
  let S := dualNext c p r
  let M := dualLow c r
  induction k with
  | zero => rfl
  | succ k ih =>
    have hSame : M (S ((S^[k]) d)) = M ((S^[k]) d) := by
      simpa only [Function.iterate_succ_apply'] using (hEq (k+1)).trans (hEq k).symm
    calc
      _ = (R).symm (dartFlip (((S^[k]) d).val)) := by
        rw [Function.iterate_succ_apply']
        exact (dualNext_low_and_rotation c p r ((S^[k]) d)).2 hSame
      _ = _ := by rw [ih,Function.iterate_succ_apply']

private theorem inverse_rotation_iterate (d e : D) (k : ℕ)
    (h : (((R : D → D)^[k])) d = e) : ((((R).symm : D → D)^[k])) e = d := by
  let rot : Equiv.Perm D := R
  have h' : (rot ^ k) d = e := by simpa only [Equiv.Perm.coe_pow,rot] using h
  have hr : (rot ^ k).symm e = d := by rw [←h',Equiv.symm_apply_apply]
  change (rot ^ k)⁻¹ e = d at hr
  rw [←inv_pow] at hr
  change (((↑(rot⁻¹) : D → D)^[k]) e) = d
  simpa only [Equiv.Perm.coe_pow] using hr

private abbrev RotationCoversOrbit : Prop :=
  ∀ d e : D, c.dartVertex d = c.dartVertex e → ∃ k, (((R) : D → D)^[k]) d = e

/-- A periodic dual orbit lies at the actual new distinguished vertex.
At a nonroot lower vertex, its inverse rotation must eventually reach a
descending dart, which is impossible for the reversed orbit darts. -/
theorem dualNext_periodic_at_point_of_orbits (hOrbit : RotationCoversOrbit c p)
    (d : DD) {period : ℕ} (hn : 0 < period)
    (hp : Function.IsPeriodicPt (dualNext c p r) period d) :
    c.dartVertex (dartFlip d.val) = r := by
  let S := dualNext c p r
  let M := dualLow c r
  have hEq₀ (k : ℕ) (hk : k ≤ period) : M ((S^[k]) d) = M d := by
    have h := dual_low_mono c p r ((S^[k]) d) (period-k)
    change M ((S^[period-k]) ((S^[k]) d)) ≤ M ((S^[k]) d) at h
    rw [←Function.iterate_add_apply,Nat.sub_add_cancel hk,hp.eq] at h
    exact le_antisymm (dual_low_mono c p r d k) h
  have hEq (k : ℕ) : M ((S^[k]) d) = M d := by
    rw [←hp.iterate_mod_apply k]
    exact hEq₀ (k % period) (Nat.mod_lt k hn).le
  by_contra hRoot
  obtain ⟨u,hu⟩ := repointedDescendingDart_covers c r _ hRoot
  obtain ⟨k,hk⟩ := hOrbit u.val (dartFlip d.val) hu
  have hInv := inverse_rotation_iterate c p u.val (dartFlip d.val) k hk
  have hU := flip_not_descending c r ((S^[k]) d)
  rw [dual_iterates_follow_rotation c p r d hEq k,hInv] at hU
  exact hU u.property

/-- Every dual trajectory of the actual re-pointed map reaches the
new point's boundary. A repeated dart exists by finiteness, and its
periodic tail can only have the new point as its lower vertex. -/
theorem dualNext_reaches_point_of_orbits (hOrbit : RotationCoversOrbit c p) (d : DD) :
    ∃ k, c.dartVertex (dartFlip
      ((((dualNext c p r)^[k]) d).val)) = r := by
  let S := dualNext c p r
  have h (a b : ℕ) (hab : a < b) (he : (S^[a]) d = (S^[b]) d) :
      c.dartVertex (dartFlip (((S^[a]) d).val)) = r := by
    have hPos : 0 < b-a := Nat.sub_pos_of_lt hab
    have hPeriod : Function.IsPeriodicPt S (b-a) ((S^[a]) d) := by
      change (S^[b-a]) ((S^[a]) d) = (S^[a]) d
      rw [← Function.iterate_add_apply,Nat.sub_add_cancel hab.le,← he]
    exact dualNext_periodic_at_point_of_orbits c p r hOrbit _ hPos hPeriod
  obtain ⟨a,b,hab,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (S^[k]) d)
  rcases lt_or_gt_of_ne hab with hAB | hBA
  · exact ⟨a,h a b hAB he⟩
  · exact ⟨b,h b a hBA he.symm⟩

/-- All descending darts arriving at the actual new point lie on the
same dual cycle, traversing its original vertex rotation in reverse. -/
theorem dualNext_point_cycle_of_orbits (hOrbit : RotationCoversOrbit c p) (d e : DD)
    (hd : c.dartVertex (dartFlip d.val) = r) (he : c.dartVertex (dartFlip e.val) = r) :
    ∃ k, ((dualNext c p r)^[k]) d = e := by
  let S := dualNext c p r
  let M := dualLow c r
  have hZero : M d = 0 := by
    change c.contour.successorGraph.dist (c.dartVertex (dartFlip d.val)) r = 0
    rw [hd,SimpleGraph.dist_self]
  have hEq (k : ℕ) : M ((S^[k]) d) = M d := by
    exact le_antisymm (dual_low_mono c p r d k) (by rw [hZero]; exact Nat.zero_le _)
  obtain ⟨k,hk⟩ := hOrbit (dartFlip e.val) (dartFlip d.val) (he.trans hd.symm)
  have hInv := inverse_rotation_iterate c p (dartFlip e.val) (dartFlip d.val) k hk
  refine ⟨k,Subtype.ext ((dartFlip : Equiv.Perm D).injective ?_)⟩
  exact (dual_iterates_follow_rotation c p r d hEq k).trans hInv

end WP.V5.Brownian.MeasuredReroot.FiniteLabelledContour
