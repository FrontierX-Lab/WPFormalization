import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.OrbitMonodromy
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentRegion
import Papers.WP.Proof.Topology.Annulus.CirclePrimitive
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles

/-! The actual attaching circle generates the stabilizer of a genuine
relative cylindrical end. This is the closed, physical zero boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

open Set
open scoped UpperHalfPlane MatrixGroups Topology Pointwise

namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel WP.V5.Stage1.CyclicFaces
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration
open WP.Topology.SimpleLoopPrimitive

private theorem cyclic_generator_of_no_proper_power {G : Type*} [Group G] [IsCyclic G]
    (a : G) (ha : ∀ b : G, ∀ m : ℕ, 2 ≤ m → b ^ m ≠ a) :
    ∀ b : G, ∃ n : ℤ, a ^ n = b := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg a)
  have hne : a ≠ 1 := by
    intro he
    apply ha 1 2 le_rfl
    rw [he, one_pow]
  have hm : g = a ∨ g = a⁻¹ := by
    cases n with
    | ofNat m =>
      have hm : g ^ m = a := by simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hn
      have hsmall : ¬ 2 ≤ m := fun h => ha g m h hm
      have hnot : m ≠ 0 := fun h => hne (by simpa only [h, pow_zero] using hm.symm)
      have hone : m = 1 := by omega
      exact Or.inl (by simpa only [hone, pow_one] using hm)
    | negSucc m =>
      have hm : (g⁻¹) ^ (m + 1) = a := by simpa only [zpow_negSucc, inv_pow] using hn
      have hsmall : ¬ 2 ≤ m + 1 := fun h => ha g⁻¹ (m + 1) h hm
      have hzero : m = 0 := by omega
      have hInv : g⁻¹ = a := by simpa only [hzero, zero_add, pow_one] using hm
      exact Or.inr (by simpa only [inv_inv] using congrArg Inv.inv hInv)
  intro b
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg b)
  rcases hm with hm | hm
  · exact ⟨k, hm ▸ hk⟩
  · refine ⟨-k, ?_⟩
    simpa only [hm, inv_zpow, zpow_neg] using hk

local notation "T" => Ici (0 : ℝ)
private def zeroRadial : T := ⟨0, by simp⟩
local notation "Z" => zeroRadial

private def cylinderZeroLoop : ClosedLoop (LoopCircle × T) where
  map := ⟨fun t => (Quot.mk loopCircleEndpoint t, Z),
    continuous_quot_mk.prodMk continuous_const⟩
  closed := congrArg (fun c : LoopCircle => (c, Z))
    (Quot.sound (show loopCircleEndpoint 0 1 from ⟨rfl, rfl⟩))

/-- The old attaching loop read directly in the zero section of the
ordinary relative end's actual closed cylinder. -/
def actualClosedEndAttachingLoop {X : Type*} [TopologicalSpace X]
    (U : Set X) (e : (LoopCircle × T) ≃ₜ U) : ClosedLoop U :=
  mapLoop ⟨e, e.continuous⟩ cylinderZeroLoop

private theorem actual_closed_end_attaching_generates {X : Type*} [TopologicalSpace X]
    (U : Set X) (e : (LoopCircle × T) ≃ₜ U) (p : U)
    (hp : (actualClosedEndAttachingLoop U e).map 0 = p) :
    ∀ b : FundamentalGroup U p,
      ∃ n : ℤ, (FundamentalGroup.fromPath ⟦(basedPath (actualClosedEndAttachingLoop U e)).cast
        hp.symm hp.symm⟧) ^ n = b := by
  subst p
  let f := actualClosedEndAttachingLoop U e
  let F : C(U, WP.Topology.SimpleLoopPrimitive.UnitAddCircle) := ⟨fun q => loopCircleHomeomorphAddCircle (e.symm q).1,
    loopCircleHomeomorphAddCircle.continuous.comp (continuous_fst.comp e.symm.continuous)⟩
  have hF : mapLoop F f = standardAddLoop := by
    apply mapLoop_eq_of_pointwise
    intro t
    change loopCircleHomeomorphAddCircle (e.symm (e (Quot.mk loopCircleEndpoint t, Z))).1 = _
    rw [e.symm_apply_apply]
    exact loopCircleHomeomorphAddCircle_mk t
  have hPrim : IsPrimitiveClass f := primitive_of_map F f (hF.symm ▸ standardAddLoop_primitive)
  let : IsCyclic (FundamentalGroup U (f.map 0)) :=
    cyclic_fundamentalGroup_of_homotopyEquiv e.symm.toHomotopyEquiv
      cyclic_fundamentalGroup_boundary_cylinder _
  intro b
  simp only [Path.cast_rfl_rfl]
  change ∃ n : ℤ, (basedClass f) ^ n = b
  exact cyclic_generator_of_no_proper_power (basedClass f) hPrim b

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual deck endpoint of the closed end's attaching loop generates
the stabilizer of the entire lifted end. The theorem concerns the actual
fixed relative cylinder and a genuine lift, with no smoothness premise. -/
theorem actual_closed_end_attaching_deck_generates
    (U : Set (OrbitSurface Γ)) (e : (LoopCircle × T) ≃ₜ U)
    (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U) (a : Γ)
    (F : Path z (a • z)) (hF : ∀ t : unitInterval, OrbitSurface.projection Γ (F t) =
      ((actualClosedEndAttachingLoop U e).map t).val) :
    MulAction.stabilizer Γ (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) z) =
      Subgroup.zpowers a := by
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace LoopCircle :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot loopCircleEndpoint))
  let : LocallyPathConnectedSpace T := (convex_Ici (0 : ℝ)).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace U := e.locallyPathConnectedSpace
  let f := actualClosedEndAttachingLoop U e
  let p : U := ⟨OrbitSurface.projection Γ z, hz⟩
  have hp : f.map 0 = p := Subtype.ext ((hF 0).symm.trans (congrArg (OrbitSurface.projection Γ) F.source))
  let q := (basedPath f).cast hp.symm hp.symm
  let c := FundamentalGroup.fromPath ⟦q⟧
  have hMono : subregionMonodromy Γ U z hz c = MulOpposite.op a :=
    subregionMonodromy_of_lift Γ U z hz a q F hF
  have hGen := actual_closed_end_attaching_generates U e p hp
  rw [← subregionDeckGroup_eq_connected_stabilizer Γ U z hz]
  ext b
  constructor
  · rintro ⟨b₀, hb₀⟩
    obtain ⟨n, hPow⟩ := hGen b₀
    have hPow' : c ^ n = b₀ := hPow
    rw [← hPow', map_zpow, hMono, ← MulOpposite.op_zpow] at hb₀
    exact Subgroup.mem_zpowers_iff.mpr ⟨n, MulOpposite.op_injective hb₀⟩
  · intro hb
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
    refine ⟨c ^ n, ?_⟩
    change subregionMonodromy Γ U z hz (c ^ n) = MulOpposite.op (a ^ n)
    rw [map_zpow, hMono, MulOpposite.op_zpow]

open WP.V5.Stage1.CyclicMetric

/-- From the genuine lifted cylinder component, take the lift of its whole
old attaching circle in that same component. Every deck return occurring
inside the component is a power of this particular old circle's endpoint. -/
theorem actual_closed_end_power_of_attaching_loop
    (U : Set (OrbitSurface Γ)) (e : (LoopCircle × T) ≃ₜ U) (z : ℍ)
    (hz : OrbitSurface.projection Γ z ∈ U) (b : Γ)
    (hb : b • z ∈ connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) z) :
    let f := mapLoop (⟨Subtype.val, continuous_subtype_val⟩ : C(U, OrbitSurface Γ))
      (actualClosedEndAttachingLoop U e)
    ∃ (F : C(unitInterval, ℍ)) (a : Γ) (n : ℤ),
      (OrbitSurface.projection Γ ∘ F = f.map) ∧ F 1 = (a : SL(2, ℝ)) • F 0 ∧ a ^ n = b := by
  let f := mapLoop (⟨Subtype.val, continuous_subtype_val⟩ : C(U, OrbitSurface Γ))
    (actualClosedEndAttachingLoop U e)
  let : PathConnectedSpace unitInterval :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by norm_num⟩)
  have hCircle : Function.Surjective (Quot.mk loopCircleEndpoint) := Quot.mk_surjective
  let : PathConnectedSpace LoopCircle := hCircle.pathConnectedSpace continuous_quot_mk
  let : PathConnectedSpace T :=
    isPathConnected_iff_pathConnectedSpace.mp ((convex_Ici (0 : ℝ)).isPathConnected nonempty_Ici)
  let : PathConnectedSpace U := e.surjective.pathConnectedSpace e.continuous
  let C := connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) z
  have hfU : f.map 0 ∈ U := ((actualClosedEndAttachingLoop U e).map 0).property
  have hi : OrbitSurface.projection Γ '' C = U := component_image_eq_region Γ U z hz
  obtain ⟨x, hx, hxπ⟩ := hi.symm ▸ hfU
  have hxU : OrbitSurface.projection Γ x ∈ U := connectedComponentIn_subset (OrbitSurface.projection Γ ⁻¹' U) z hx
  obtain ⟨F, hF, hF0⟩ :=
    (OrbitSurface.projection_isCoveringMap Γ).exists_path_lifts f.map x hxπ.symm
  have hπ : OrbitSurface.projection Γ x = OrbitSurface.projection Γ (F 1) :=
    hxπ.trans (f.closed.trans (congrFun hF 1).symm)
  obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ x (F 1)).mp hπ
  let P : Path x (a • x) := ⟨F, hF0, ha.symm⟩
  have hP (t : unitInterval) : OrbitSurface.projection Γ (P t) =
      ((actualClosedEndAttachingLoop U e).map t).val := congrFun hF t
  have hGen := actual_closed_end_attaching_deck_generates Γ U e x hxU a P hP
  have hStab := mem_component_stabilizer_of_point Γ U z b z (mem_connectedComponentIn hz) hb
  rw [connectedComponentIn_eq hx, hGen] at hStab
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hStab
  have hEnd : F 1 = (a : SL(2, ℝ)) • F 0 := by
    rw [hF0]
    exact ha.symm
  exact ⟨F, a, n, hF, hEnd, hn⟩

end WP.V5.Stage1.DenseCuspZero
