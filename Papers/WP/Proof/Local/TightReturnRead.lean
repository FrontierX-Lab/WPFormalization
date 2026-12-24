import Papers.WP.Proof.Local.TightReturnLoops
import Papers.WP.Proof.Critical.ShortConfigurationRecordingEssentialBoundary

/-! Both returning cuffs are represented by disjoint oriented simple loops. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function unitInterval
open scoped unitInterval UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightReturn
open WP.V5.Stage1.LeafNeighborhood
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.GeodesicNeighborhood
open WP.Geometry.HyperbolicModel FreeLoops

variable {Γ : Subgroup SL(2, ℝ)}
local notation "π₀" => OrbitSurface.projection Γ
local notation "Loop" => ClosedLoop (OrbitSurface Γ)

open Axial

def Drawn (x y : Γ) : Prop :=
  ∃ f g : Loop, f.Simple ∧ g.Simple ∧ Disjoint f.trace g.trace ∧ Reads f x ∧ Reads g y

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 1400000 in
-- The dart labels determine which boundary loop is reversed.
theorem returning (u a : ℝ → ℍ) (hu : Isometry u) (ha : Isometry a) (L b r : ℝ)
    (hb : 0 < b) (hbL : b < L) (hr : 0 < r)
    (hPer : Periodic ((π₀) ∘ u) L)
    (hInj : InjOn ((π₀) ∘ u) (Ico 0 L))
    (hArc : InjOn ((π₀) ∘ a) (Icc 0 r))
    (q p : Γ) (hx : a 0 = u 0) (hy : a r = (q : SL(2, ℝ)) • u b)
    (hv : u L = (p : SL(2, ℝ)) • u 0)
    (hAway : ∀ t ∈ Ioo 0 r, (π₀) (a t) ∉ range ((π₀) ∘ u))
    (P : SL(2, ℝ)) (s : ℝ) (hP : ∀ t, conjugateAxis P (s + t) = u t)
    (hSide : ∀ t ∈ Ioo 0 r, (P⁻¹ • a t).re < 0)
    (hSide' : ∀ t ∈ Ioo 0 r, (P⁻¹ • ((q : SL(2, ℝ))⁻¹ • a t : ℍ)).re < 0) :
    Drawn q (q * p)⁻¹ := by
  let U := (π₀) ∘ u
  let A := (π₀) ∘ a
  have h₀ : A 0 = U 0 := congrArg (π₀) hx
  have h₁ : A r = U b :=
    (congrArg (π₀) hy).trans (OrbitSurface.projection_smul Γ q _)
  have h₂ : U L = U 0 := by simpa only [zero_add] using hPer 0
  let Q := (q : SL(2, ℝ)) * P
  have hQ (t : ℝ) : conjugateAxis Q (s + t) = (q : SL(2, ℝ)) • u t := by
    rw [← hP t]
    exact mul_smul _ _ _
  have hF (t) : (π₀) (conjugateAxis Q (s + b + t)) = (π₀) (u (b + t)) := by
    rw [add_assoc, hQ]
    exact OrbitSurface.projection_smul Γ q _
  have hS (t) (ht : t ∈ Ioo 0 r) : (Q⁻¹ • a (r - t)).re < 0 := by
    unfold Q
    rw [mul_inv_rev, mul_smul]
    exact hSide' _ ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  obtain ⟨N,D,M,_,_,_,_,_,e,he⟩ := exists_actual_oriented_returning_boundary_cycles
    Γ u a hu ha L b r hb hbL hr hPer hInj hArc h₀ h₁ hAway P Q s (s + b)
    (by rw [hx, ← hP 0, add_zero]) (hy.trans (hQ b).symm)
    (fun t => congrArg (π₀) (hP t)) hF hSide hS univ isOpen_univ (subset_univ _)
  let C := WP.Topology.FiniteCyclicInterval.classics
  let W := fun i => NeighborhoodData.frontierLoop N D (cycleClosedLoop N D.rotation C (e i))
  have hs (i) : (W i).Simple :=
    NeighborhoodData.frontierLoop_simple N D _ (cycleClosedLoop_simple N D.rotation C (e i))
  refine ⟨W 1,W 2,hs _,hs _,NeighborhoodData.frontierLoop_disjoint N D _ _
    (cycleClosedLoop_traces_disjoint N D.rotation C (e.injective.ne (by decide))),?_,?_⟩
  · have h := named U A ((OrbitSurface.continuous_projection Γ).comp hu.continuous)
      ((OrbitSurface.continuous_projection Γ).comp ha.continuous) L b r h₀ h₁ h₂
      N D M (e 1) 1 (by decide) (he 1)
    have h' := arms u a hu.continuous ha.continuous r b 0 q 1 hx hy
      (by rw [Subgroup.coe_one, one_smul]) h₁ h₀
    rw [mul_one] at h'
    exact follow (h.resolve_right (fun hh => (by decide : (1 : Fin 3) ≠ 2) hh.1)).2 h'
  have h := named U A ((OrbitSurface.continuous_projection Γ).comp hu.continuous)
    ((OrbitSurface.continuous_projection Γ).comp ha.continuous) L b r h₀ h₁ h₂
    N D M (e 2) 2 (by decide) (he 2)
  exact follow (h.resolve_left (fun hh => (by decide : (2 : Fin 3) ≠ 1) hh.1)).2
    (back (arms u a hu.continuous ha.continuous r b L q p hx hy hv h₁ (h₀.trans h₂.symm)))

end WP.V5.GenuineChildCut.TightReturn
end
