import Papers.WP.Proof.Geometry.ActualFirstExteriorArcEndpoints.Return
import Papers.WP.Proof.Local.AnnularHull.CutLines
import Papers.WP.Proof.Geometry.HyperbolicFreeLoops
import Papers.WP.Proof.Critical.ShortConfigurationRecordingDiskAvoidance

/-! An actual returning excursion closed along the old waist cannot bound
an empty disk. This is detected by the two different physical waist lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane MatrixGroups Topology Classical

namespace WP.V5.Stage1.LeafNeighborhood

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FreeLoops Axial
open WP.V5.Stage1.FirstExteriorArc
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ

omit [DiscreteTopology ↥Γ] in
/-- The geodesic segment of a returning excursion cannot have both endpoints
on a single lift of the waist it avoids on its open interval. -/
theorem moving_edge_returning_endpoints_not_on_one_lift
    (c : Classes.Primitive Γ) (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hAway : ∀ t ∈ Ioo 0 ℓ, π (a t) ∉ Classes.trace Γ c)
    (δ : Γ) (hEnd : a ℓ ∈ axisLift Γ c δ) :
    a 0 ∉ axisLift Γ c δ := by
  intro hStart
  have hApart : a 0 ≠ a ℓ := ha.injective.ne hℓ.ne
  rw [axisLift_eq_normalized] at hStart hEnd
  have hLine := isometric_line_eq_axis_of_two_points a ha _ (a 0) (a ℓ) hApart
    (mem_range_self 0) (mem_range_self ℓ) hStart hEnd
  apply hAway (ℓ/2) ⟨by linarith,by linarith⟩
  rw [← projection_axisLift Γ c δ]
  apply mem_image_of_mem
  rw [axisLift_eq_normalized, ← hLine]
  exact mem_range_self _

private def arcPath (a : ℝ → ℍ) (ha : Continuous a) (ℓ : ℝ) : Path (a 0) (a ℓ) where
  toContinuousMap := ⟨fun t => a (ℓ*t.val), ha.comp (continuous_const.mul continuous_subtype_val)⟩
  source' := by simp
  target' := by simp

def returningArcWaistLoop (a : ℝ → ℍ) (ha : Continuous a) (ℓ : ℝ)
    (p : Path (π (a ℓ)) (π (a 0))) : ClosedLoop (OrbitSurface Γ) :=
  let q := ((arcPath a ha ℓ).map (OrbitSurface.continuous_projection Γ)).trans p
  ⟨q.toContinuousMap,q.source.trans q.target.symm⟩

/-- No original loop formed by the returning geodesic segment and a path
along its old waist is freely homotopic to a point. The return path need
not have a specified orientation or winding number. -/
theorem moving_edge_returning_arc_closed_along_waist_noncontractible
    (c : Classes.Primitive Γ) (hs : InjOn (π ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hAway : ∀ t ∈ Ioo 0 ℓ, π (a t) ∉ Classes.trace Γ c)
    (p : Path (π (a ℓ)) (π (a 0))) (hp : range p ⊆ Classes.trace Γ c)
    (z : OrbitSurface Γ) :
    ¬ (returningArcWaistLoop Γ a ha.continuous ℓ p).FreelyHomotopic ⟨ContinuousMap.const _ z,rfl⟩ := by
  intro hCont
  let cov := OrbitSurface.projection_isCoveringMap Γ
  let R := cov.liftPath p.toContinuousMap (a ℓ) p.source
  have hR : π ∘ R = p := cov.liftPath_lifts p.toContinuousMap (a ℓ) p.source
  have hR₀ : R 0 = a ℓ := cov.liftPath_zero p.toContinuousMap (a ℓ) p.source
  let rp : Path (a ℓ) (R 1) := ⟨R,hR₀,rfl⟩
  let P := (arcPath a ha.continuous ℓ).trans rp
  have hP : π ∘ P.toContinuousMap = (returningArcWaistLoop Γ a ha.continuous ℓ p).map := by
    funext t
    change π (((arcPath a ha.continuous ℓ).trans rp) t) =
      (((arcPath a ha.continuous ℓ).map (OrbitSurface.continuous_projection Γ)).trans p) t
    rw [Path.trans_apply,Path.trans_apply]
    split_ifs
    · rfl
    · exact congrFun hR _
  have hUp : range R ⊆ upstairsCut Γ ({c} : Finset (Classes.Primitive Γ)) := by
    rintro _ ⟨t,rfl⟩
    refine ⟨c,Finset.mem_singleton_self _,?_⟩
    have ht : π (R t) = p t := congrFun hR t
    rw [ht]
    exact hp (mem_range_self t)
  obtain ⟨d,hd,δ,hLine⟩ := WP.V5.Local.AnnularHull.preconnected_cut_subset_line Γ {c}
    (fun v hv => (Finset.mem_singleton.mp hv).symm ▸ hs)
    (fun v hv w hw hne => (hne ((Finset.mem_singleton.mp hv).trans
      (Finset.mem_singleton.mp hw).symm)).elim)
    (range R) hUp (isPreconnected_range R.continuous) (range_nonempty _)
  rw [Finset.mem_singleton.mp hd] at hLine
  have hEnd : a ℓ ∈ axisLift Γ c δ := hR₀ ▸ hLine (mem_range_self 0)
  have hNot : R 1 ≠ a 0 := fun h =>
    moving_edge_returning_endpoints_not_on_one_lift Γ c a ha ℓ hℓ hAway δ hEnd
      (h ▸ hLine (mem_range_self 1))
  have hProj : π (a 0) = π (R 1) :=
    p.target.symm.trans (congrFun hR 1).symm
  obtain ⟨ε,hε⟩ := (OrbitSurface.projection_eq_iff Γ (a 0) (R 1)).mp hProj
  have hE : P.toContinuousMap 1 = (ε : SL(2,ℝ)) • P.toContinuousMap 0 := by
    rw [show P.toContinuousMap 1 = R 1 from P.target,
      show P.toContinuousMap 0 = a 0 from P.source]
    change R 1 = ε • a 0
    exact hε.symm
  obtain ⟨L,hL,hL₁⟩ := exists_lift_of_freelyHomotopic Γ _ _ hCont P.toContinuousMap hP ε hE
  let C : C(unitInterval,ℍ) := ContinuousMap.const _ (L 0)
  have hStart : z = π (L 0) := (congrFun hL 0).symm
  have hC : π ∘ C = (ContinuousMap.const unitInterval z : C(unitInterval,_)) :=
    funext fun _ => hStart.symm
  have hEq : (L : unitInterval → ℍ) = C :=
    ((cov.eq_liftPath_iff hStart).mpr ⟨L.continuous,hL,rfl⟩).trans
      ((cov.eq_liftPath_iff hStart).mpr ⟨C.continuous,hC,rfl⟩).symm
  have hFix : ε • L 0 = L 0 := hL₁.symm.trans (congrFun hEq 1)
  have hOne : ε = 1 := IsCancelSMul.eq_one_of_smul hFix
  apply hNot
  rw [← hε,hOne,one_smul]


/-- An actual circle in the free class of a returning-arc closure cannot
bound a disk on either side. This uses the existing literal disk model. -/
theorem moving_edge_returning_frontier_cannot_bound_disk
    (c : Classes.Primitive Γ) (hs : InjOn (π ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (a : ℝ → ℍ) (ha : Isometry a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hAway : ∀ t ∈ Ioo 0 ℓ, π (a t) ∉ Classes.trace Γ c)
    (p : Path (π (a ℓ)) (π (a 0))) (hp : range p ⊆ Classes.trace Γ c)
    (f : ClosedLoop (OrbitSurface Γ))
    (hf : (returningArcWaistLoop Γ a ha.continuous ℓ p).UnorientedFreelyHomotopic f) :
    ¬ Nonempty (DiskBoundedBy f) := by
  rintro ⟨D⟩
  have hTrace : f.trace ⊆ range D.map := by
    rw [← D.frontier_eq]
    let : CompactSpace ClosedDisk :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)
    exact frontier_subset_closure.trans (isCompact_range D.map.continuous).isClosed.closure_eq.subset
  obtain ⟨z,hz⟩ := WP.Critical.ShortConfiguration.disk_loop_nullhomotopic D f hTrace
  have h := moving_edge_returning_arc_closed_along_waist_noncontractible Γ c hs a ha ℓ hℓ hAway p hp z
  rcases hf with hf | hf
  · exact h (WP.Critical.ShortConfiguration.ClosedLoop.homotopy_trans hf hz)
  · have hz' := WP.Critical.ShortConfiguration.ClosedLoop.homotopy_reverse hz
    have he : (WP.Critical.ShortConfiguration.ClosedLoop.constant z).reverse =
        WP.Critical.ShortConfiguration.ClosedLoop.constant z := by
      apply WP.Critical.ShortConfiguration.ClosedLoop.ext_map
      ext t
      rfl
    rw [he] at hz'
    exact h (WP.Critical.ShortConfiguration.ClosedLoop.homotopy_trans hf hz')

end WP.V5.Stage1.LeafNeighborhood
