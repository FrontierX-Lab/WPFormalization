import Papers.WP.Proof.Geometry.ActualNativeCyclicFaces.OrbitMonodromy
import Mathlib.Topology.Algebra.Module.LocallyConvex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Stage1.CyclicFaces
open Set _root_.Topology
open WP.Geometry.HyperbolicModel
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual monodromy image of a cyclic based loop group is generated
by one genuinely produced SAME-group element, not a chosen generator field. -/
theorem subregionDeckGroup_eq_zpowers_of_cyclic_pi1
    (U : Set (OrbitSurface Γ)) (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U)
    [IsCyclic (FundamentalGroup U ⟨OrbitSurface.projection Γ z,hz⟩)] :
    ∃ g : Γ, subregionDeckGroup Γ U z hz = Subgroup.zpowers g := by
  let f := subregionMonodromy Γ U z hz
  obtain ⟨q,hq⟩ := IsCyclic.exists_generator
    (α := FundamentalGroup U ⟨OrbitSurface.projection Γ z,hz⟩)
  let g := (f q).unop
  refine ⟨g,?_⟩
  ext d
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hq c)
    refine Subgroup.mem_zpowers_iff.mpr ⟨n,?_⟩
    apply MulOpposite.op_injective
    have h := congrArg f hn
    rw [map_zpow] at h
    calc
      MulOpposite.op (g ^ n) = (f q) ^ n := by simp only [g,MulOpposite.op_zpow,MulOpposite.op_unop]
      _ = f c := h
      _ = MulOpposite.op d := hc
  · intro hd
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hd
    refine ⟨q^n,?_⟩
    change f (q^n) = MulOpposite.op d
    rw [map_zpow]
    apply MulOpposite.unop_injective
    simpa only [MulOpposite.unop_zpow,MulOpposite.unop_op,g] using hn

/-- Exact cyclicity of the ACTUAL full-cover connected-component
stabilizer, including a possibly trivial group. No nontrivial or parabolic
classification is silently added. -/
theorem connected_stabilizer_eq_zpowers_of_cylinder
    {T : Type*} [TopologicalSpace T] [ContractibleSpace T] [LocallyPathConnectedSpace T]
    (U : Set (OrbitSurface Γ)) (e : (LoopCircle × T) ≃ₜ U)
    (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U) :
    ∃ g : Γ, MulAction.stabilizer Γ
      (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) z) = Subgroup.zpowers g := by
  let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0:ℝ) 1).locallyPathConnectedSpace
  let : LocallyPathConnectedSpace LoopCircle :=
    inferInstanceAs (LocallyPathConnectedSpace (Quot loopCircleEndpoint))
  let : LocallyPathConnectedSpace U := e.locallyPathConnectedSpace
  let : IsCyclic (FundamentalGroup U ⟨OrbitSurface.projection Γ z,hz⟩) :=
    cyclic_fundamentalGroup_of_homotopyEquiv e.symm.toHomotopyEquiv
      cyclic_fundamentalGroup_circle_contractible _
  obtain ⟨g,hg⟩ := subregionDeckGroup_eq_zpowers_of_cyclic_pi1 Γ U z hz
  exact ⟨g,(subregionDeckGroup_eq_connected_stabilizer Γ U z hz).symm.trans hg⟩

/-- The genuine half-closed cylinder also has the literal connected
stabilizer conclusion, without pretending it is an open subset of H2. -/
theorem connected_stabilizer_eq_zpowers_of_boundary_cylinder
    (U : Set (OrbitSurface Γ)) (e : (LoopCircle × Ici (0:ℝ)) ≃ₜ U)
    (z : ℍ) (hz : OrbitSurface.projection Γ z ∈ U) :
    ∃ g : Γ, MulAction.stabilizer Γ
      (connectedComponentIn (OrbitSurface.projection Γ ⁻¹' U) z) = Subgroup.zpowers g := by
  let : ContractibleSpace (Ici (0:ℝ)) := (convex_Ici (0:ℝ)).contractibleSpace ⟨0,by simp⟩
  let : LocallyPathConnectedSpace (Ici (0:ℝ)) := (convex_Ici (0:ℝ)).locallyPathConnectedSpace
  exact connected_stabilizer_eq_zpowers_of_cylinder Γ U e z hz

end WP.V5.Stage1.CyclicFaces
