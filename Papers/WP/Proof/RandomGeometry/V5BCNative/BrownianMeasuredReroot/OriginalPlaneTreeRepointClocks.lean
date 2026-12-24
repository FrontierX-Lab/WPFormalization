import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeQuotientChains
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRankDistanceLimit
import Batteries.Tactic.OpenPrivate

/-! Relate clocks in the two encodings by the actual rooted rotation
isomorphism. Distortion at the root and at the special vertex is at most one edge. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open SignedPlaneTree FiniteLabelledContour
variable {m : ℕ} (hm : 0 < m) {s t : SignedPlaneTree m}
  (g : RootedQuadRotation.Iso (s.rotation hm) (t.rotation hm))

local notation "T" => contourIso hm s t g

private theorem transport_first :
    T (s.firstDart hm) = t.firstDart hm ∨ T (s.firstDart hm) = dartFlip (t.firstDart hm) := by
  have hRoot : T (s.rootDart hm) = t.rootDart hm := by
    apply (quadDartEquiv t.duration).injective
    rw [contourIso_dart]
    exact g.root_eq
  have hStart : s.firstDart hm = s.rootDart hm ∨ s.firstDart hm = dartFlip (s.rootDart hm) := by
    unfold firstDart rootDart
    cases s.2
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hStart with h | h
  · rw [h, hRoot]
    unfold firstDart rootDart
    cases t.2
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [h, contourIso_flip, hRoot]
    unfold firstDart rootDart
    cases t.2
    · exact Or.inr rfl
    · exact Or.inl rfl

def point (s : SignedPlaneTree m) (u : I) : s.Point := some (vertex hm s.1 u)

def Carries (u v : I) : Prop :=
  (t.graph hm).dist (send hm g (point hm s u)) (point hm t v) ≤ 1

theorem carries_symm {u v : I} (h : Carries hm g u v) : Carries hm g.symm v u := by
  unfold Carries
  rw [← send_dist hm g, send_right_inverse, SimpleGraph.dist_comm]
  exact h

theorem carries_exists (u : I) : ∃ v : I, Carries hm g u v := by
  obtain ⟨v, hv⟩ := represents_exists hm t.1 (send hm g (point hm s u))
  refine ⟨v, ?_⟩
  unfold Carries
  rw [SimpleGraph.dist_comm]
  exact represents_dist hm t.1 v _ hv

theorem point_zero (s : SignedPlaneTree m) :
    point hm s 0 = (s.contour hm).dartVertex (s.firstDart hm) := by
  have h : (slot m 0).val = 0 := by
    change ⌊((2 * m : ℕ) : ℝ) * 0⌋₊ = 0
    rw [mul_zero, Nat.floor_zero]
  unfold point vertex
  rw [h, show (s.contour hm).contour.corner 0 = _ from
    (s.contour hm).contour_corner_fin ⟨0, (s.contour hm).size_pos⟩]
  rfl

theorem carries_root : Carries hm g 0 0 := by
  unfold Carries
  rw [point_zero, point_zero]
  have hD : send hm g ((s.contour hm).dartVertex (s.firstDart hm)) =
      (t.contour hm).dartVertex (contourIso hm s t g (s.firstDart hm)) := by
    unfold send
    rw [← s.vertex_atDart, Equiv.symm_apply_apply, contourIso_vertex, t.vertex_atDart]
  rw [hD]
  rcases transport_first hm g with h | h
  · rw [h, SimpleGraph.dist_self]
    omega
  · rw [h, SimpleGraph.dist_comm]
    exact (SimpleGraph.dist_eq_one_iff_adj.mpr
      (((t.contour hm).adjacent_iff_exists_dart _ _).mpr ⟨_, rfl, rfl⟩)).le

private theorem dist_pair {x y a b : t.Point}
    (hx : (t.graph hm).dist x a ≤ 1) (hy : (t.graph hm).dist y b ≤ 1) :
    ((t.graph hm).dist x y : ℝ) ≤ (t.graph hm).dist a b + 2 := by
  have tr (p q r : t.Point) : (t.graph hm).dist p r ≤
      (t.graph hm).dist p q + (t.graph hm).dist q r :=
    (t.contour hm).repointed_successorGraph_connected.dist_triangle
  rw [SimpleGraph.dist_comm] at hy
  have h := tr x a y
  have h' := tr a b y
  exact_mod_cast (show (t.graph hm).dist x y ≤ (t.graph hm).dist a b + 2 by omega)

theorem carries_error {u v u' v' : I} (h : Carries hm g u v) (h' : Carries hm g u' v') :
    dist (distancePath hm s.1 (u, u')) (distancePath hm t.1 (v, v')) ≤ 14 * scale m := by
  have h₁ := dist_pair hm h h'
  have h₂ := dist_pair hm (carries_symm hm g h) (carries_symm hm g h')
  rw [send_dist] at h₁ h₂
  have hp := (scale_pos m).le
  have hi : dist (slotDistance hm s.1 u u') (slotDistance hm t.1 v v') ≤ 2 * scale m := by
    change dist (scale m * ((s.graph hm).dist (point hm s u) (point hm s u') : ℝ))
      (scale m * ((t.graph hm).dist (point hm t v) (point hm t v') : ℝ)) ≤ _
    rw [Real.dist_eq, abs_le]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left h₂ hp]
    · linarith only [mul_le_mul_of_nonneg_left h₁ hp]
  have ht := distancePath_error hm t.1 v v'
  rw [dist_comm] at ht
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add
    (distancePath_error hm s.1 u u') hi) ht).trans_eq ?_)
  ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
