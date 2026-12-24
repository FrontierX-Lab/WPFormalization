import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.TwoMarkedBoundaryDarts
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeReturningSpine
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.TwoDartBoundaryFloor
import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.PeriodicCuffPathReparametrization

/-! The old cuff boundary walk follows the same original closed geodesic,
up to variable speed and a shift of the chosen starting point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function unitInterval
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry WP.Geometry.HyperbolicModel
open WP.V5.Stage1.GeodesicNeighborhood

/-- The original projected periodic cuff traversed once from its
written real origin. -/
def actualPeriodicProjectedCuff (Γ : Subgroup SL(2, ℝ)) (u : ℝ → ℍ)
    (hu : Isometry u) (L : ℝ) (hPer : Periodic (OrbitSurface.projection Γ ∘ u) L) :
    ClosedLoop (OrbitSurface Γ) where
  map := ⟨fun t => OrbitSurface.projection Γ (u (t.val * L)),
    ((OrbitSurface.continuous_projection Γ).comp hu.continuous).comp
      (continuous_subtype_val.mul continuous_const)⟩
  closed := by
    change OrbitSurface.projection Γ (u (0 * L)) = OrbitSurface.projection Γ (u (1 * L))
    rw [zero_mul,one_mul]
    have h : OrbitSurface.projection Γ (u (0+L)) = OrbitSurface.projection Γ (u 0) := hPer 0
    simpa only [zero_add] using h.symm

private def realPhasePath (s t : ℝ) : Path s t where
  toFun r := s + r.val * (t - s)
  continuous_toFun := continuous_const.add (continuous_subtype_val.mul continuous_const)
  source' := by simp
  target' := by simp

open Classical in
/-- The old actual returning boundary cycle is the same original periodic
cuff, with the canonical two-dart subdivision allowed to start at either
of its two physical contacts. -/
theorem actual_returning_old_boundary_freelyHomotopic_cuff
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (u a : ℝ → ℍ) (hu : Isometry u) (L b ell : ℝ)
    (hPer : Periodic (OrbitSurface.projection Γ ∘ u) L)
    (N : EmbeddedNetwork.{0, 0} (OrbitSurface Γ)) (D : NeighborhoodData N)
    (E : RecordedThreeEdges N ![0, b, 0] ![b, L, ell]
      ![OrbitSurface.projection Γ ∘ u, OrbitSurface.projection Γ ∘ u,
        OrbitSurface.projection Γ ∘ a])
    (c : D.rotation.BoundaryCycle N)
    (hC : D.rotation.cycleDarts N c = {(E.index 0,false),(E.index 1,false)}) :
    (NeighborhoodData.frontierLoop N D
      (cycleClosedLoop N D.rotation WP.Topology.FiniteCyclicInterval.classics c)).FreelyHomotopic
      (actualPeriodicProjectedCuff Γ u hu L hPer) := by
  let f : C(ℝ, OrbitSurface Γ) :=
    ⟨OrbitSurface.projection Γ ∘ u, (OrbitSurface.continuous_projection Γ).comp hu.continuous⟩
  have hF : Periodic f L := hPer
  let C := WP.Topology.FiniteCyclicInterval.classics
  let W := cycleClosedLoop N D.rotation C c
  let old := actualPeriodicProjectedCuff Γ u hu L hPer
  have hDifferent : ((E.index 0,false) : NetworkDart N) ≠ (E.index 1,false) := by
    intro h
    exact (by decide : (0 : Fin 3) ≠ 1) (E.index.injective (congrArg Prod.fst h))
  obtain ⟨hSize,hOrder⟩ := actual_two_marked_boundary_darts_canonical_order
    N D.rotation c (E.index 0,false) (E.index 1,false) hDifferent hC
  let j₀ : Fin (D.rotation.cycleDarts N c).card := ⟨0,by omega⟩
  let j₁ : Fin (D.rotation.cycleDarts N c).card := ⟨1,by omega⟩
  have hD₀ (r : I) : dartPoint N ((E.index 0,false),r) = f (r.val*b) := by
    have hF₀ : N.curve (E.index 0) = f := congrFun E.curve_eq 0
    have hS₀ : N.start (E.index 0) = 0 := congrFun E.start_eq 0
    have hT₀ : N.finish (E.index 0) = b := congrFun E.finish_eq 0
    change N.curve (E.index 0)
      ((1-r.val) * N.start (E.index 0) + r.val * N.finish (E.index 0)) = _
    rw [hF₀,hS₀,hT₀,mul_zero,zero_add]
  have hD₁ (r : I) : dartPoint N ((E.index 1,false),r) = f (b+r.val*(L-b)) := by
    have hF₁ : N.curve (E.index 1) = f := congrFun E.curve_eq 1
    have hS₁ : N.start (E.index 1) = b := congrFun E.start_eq 1
    have hT₁ : N.finish (E.index 1) = L := congrFun E.finish_eq 1
    change N.curve (E.index 1)
      ((1-r.val) * N.start (E.index 1) + r.val * N.finish (E.index 1)) = _
    rw [hF₁,hS₁,hT₁]
    congr 1
    ring
  have hCompose (s t : ℝ) (h₀ : t + L = s) :
      f t = f s := by rw [← h₀,hF]
  have hStep (p q : ℝ)
      (hFirst : ∀ r : I, dartPoint N ((cycleDartEquiv N D.rotation c j₀).val,r) =
        f (p + r.val * (q - p)))
      (hSecond : ∀ r : I, dartPoint N ((cycleDartEquiv N D.rotation c j₁).val,r) =
        f (q + r.val * (p + L - q))) :
      (NeighborhoodData.walkLoop N D W).FreelyHomotopic old := by
    let A := realPhasePath p q
    let B := realPhasePath q (p + L)
    let P := A.map f.continuous
    let Q := (B.map f.continuous).cast rfl (hF p).symm
    have hMap : (NeighborhoodData.walkLoop N D W).map = (P.trans Q).toContinuousMap :=
      actual_two_dart_boundary_floor_eq_path_trans N D.rotation c hSize P Q hFirst hSecond
    let v : C(I, ℝ) := ⟨fun t => t.val * L,continuous_subtype_val.mul continuous_const⟩
    have hv : v 1 = v 0 + L := by simp [v]
    let U := (A.trans B).toContinuousMap
    have hU : U 1 = U 0 + L := by
      change (A.trans B) 1 = (A.trans B) 0 + L
      rw [(A.trans B).target,(A.trans B).source]
    apply actual_periodic_cuff_freelyHomotopic_of_phase_paths f L hF _ old U v hU hv
    · intro r
      change (NeighborhoodData.walkLoop N D W).map r = f ((A.trans B) r)
      rw [hMap]
      change (P.trans Q) r = f ((A.trans B) r)
      by_cases hr : r.val ≤ 1 / 2
      · rw [Path.trans_apply,dite_eq_left hr,Path.trans_apply,dite_eq_left hr]
        rfl
      · rw [Path.trans_apply,dite_eq_right hr,Path.trans_apply,dite_eq_right hr]
        rfl
    · intro t
      rfl
  have hOld := NeighborhoodData.frontier_homotopic_walk N D W
  rcases hOrder with ⟨h0,h1⟩ | ⟨h1,h0⟩
  · apply ClosedLoop.homotopy_trans hOld
    apply hStep 0 b
    · intro r
      rw [h0,hD₀]
      simp only [zero_add,sub_zero]
    · intro r
      rw [h1,hD₁]
      simp only [zero_add]
  · apply ClosedLoop.homotopy_trans hOld
    apply hStep b L
    · intro r
      rw [h1,hD₁]
    · intro r
      rw [h0,hD₀]
      exact hCompose (L + r.val*(b+L-L)) (r.val*b) (by ring)

end WP.V5.Stage1.LeafNeighborhood
