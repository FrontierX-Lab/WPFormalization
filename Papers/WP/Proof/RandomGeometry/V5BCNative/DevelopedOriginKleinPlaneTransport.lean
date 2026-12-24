import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinRoofTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAtlasLocal

/-! A common interior point of two actual atlas tiles under the roof
transport identifies their projective planes on the closed disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

/-- The exact projective equality of actual roofs extends to the entire
closed parts of two atlas planes that agree at a common interior. -/
theorem actual_origin_atlas_planes_transport_of_interior (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val) (g : GL (Fin 2) ℝ)
    (A : Vertex (.inl t.val) × R.cusps.lift.group)
    (B : Vertex (.inl s.val) × S.cusps.lift.group) (c : ℝ)
    (hRoof : ∀ p ∈ ball (0 : ℂ) 1,
      kleinActionDenom g p * finiteOriginKleinRoof s S (kleinAction g p) =
        c * finiteOriginKleinRoof t R p)
    {q : ℂ} (hA : q ∈ interior (finiteOriginKleinAtlasTile t R A))
    (hB : kleinAction g q ∈ interior (finiteOriginKleinAtlasTile s S B))
    (p : ℂ) (hp : p ∈ closedBall (0 : ℂ) 1) :
    kleinActionDenom g p * finiteOriginKleinAtlasPlane s S B (kleinAction g p) =
      c * finiteOriginKleinAtlasPlane t R A p := by
  let K := kleinAction g
  let d := kleinActionDenom g
  let P := finiteOriginKleinAtlasPlane t R A
  let Q := finiteOriginKleinAtlasPlane s S B
  let U := interior (finiteOriginKleinAtlasTile t R A)
  let V := interior (finiteOriginKleinAtlasTile s S B)
  let W := U ∩ K ⁻¹' V
  let path (a : ℝ) := (1 - a) • q + a • p
  have hBall : q ∈ ball (0 : ℂ) 1 := (interior_subset hA).1
  have hq : q ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hBall
  have hAt : ContinuousAt K q :=
    (continuousOn_kleinAction_closedDisk g q hq).continuousAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hBall) ball_subset_closedBall)
  have hW : W ∈ 𝓝 q := inter_mem (isOpen_interior.mem_nhds hA)
    (hAt (isOpen_interior.mem_nhds hB))
  have hPath : Continuous path := by dsimp only [path]; fun_prop
  have hZero : path 0 = q := by simp [path]
  have hNear : path ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
    hPath.continuousAt (by simpa only [hZero] using hW)
  obtain ⟨r,hr,hIn⟩ := Metric.mem_nhds_iff.mp hNear
  let a := min r 1 / 2
  have ha : 0 < a := half_pos (lt_min hr zero_lt_one)
  have har : a < r := by
    have h := min_le_left r 1
    dsimp only [a]
    linarith only [h,hr]
  have ha1 : 0 ≤ 1 - a := by
    have h := min_le_right r 1
    dsimp only [a]
    linarith only [h]
  have haB : a ∈ ball (0 : ℝ) r := by
    rw [mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos ha]
    exact har
  have hAtW (x : ℂ) (hx : x ∈ W) : d x * Q (K x) = c * P x := by
    have hxA := interior_subset hx.1
    have hxB := interior_subset hx.2
    have hEq := hRoof x hxA.1
    rwa [finiteOriginKleinRoof_eq_plane_all s S B _ hxB,
      finiteOriginKleinRoof_eq_plane_all t R A _ hxA] at hEq
  have hPathEq := hAtW (path a) (hIn haB)
  have hBase := hAtW q ⟨hA,hB⟩
  have hSum : 1 - a + a = 1 := by ring
  have hComb := actual_origin_atlas_plane_pullback_combo s S B g q p hq hp (1 - a) a ha1 ha.le hSum
  have hP : P (path a) = (1 - a) * P q + a * P p :=
    kleinTrianglePlane_combo _ _ _ _ _ _ _ _ _ _ hSum
  change d (path a) * Q (K (path a)) = (1 - a) * (d q * Q (K q)) +
    a * (d p * Q (K p)) at hComb
  rw [hP,hComb,hBase] at hPathEq
  have hCancel : a * (d p * Q (K p)) = a * (c * P p) := by linarith only [hPathEq]
  exact mul_left_cancel₀ ha.ne' hCancel

end WP.V5.Brownian.BC
