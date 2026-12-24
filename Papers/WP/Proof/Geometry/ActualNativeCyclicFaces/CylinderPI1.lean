import Papers.WP.Proof.Geometry.CyclicActionProper
import Papers.WP.Proof.Geometry.HyperbolicLoops
import Papers.WP.Proof.Critical.ShortConfigurationBoundaryCycles
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Analysis.Convex.Contractible
import Mathlib.GroupTheory.SpecificGroups.Cyclic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CyclicFaces
open Set CategoryTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration

/-- Opposite-loop conventions preserve actual cyclicity. -/
theorem cyclic_opposite (G : Type*) [Group G] [IsCyclic G] : IsCyclic Gᵐᵒᵖ := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := G)
  refine ⟨MulOpposite.op g,?_⟩
  intro x
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp (hg x.unop)
  exact ⟨n,by simpa only [MulOpposite.op_zpow,MulOpposite.op_unop] using congrArg MulOpposite.op hn⟩

/-- Homotopy equivalence transports cyclicity of the real based loop
GROUP, without assuming a generator or supplying a new topology field. -/
theorem cyclic_fundamentalGroup_of_homotopyEquiv
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y)
    (hY : ∀ y : Y, IsCyclic (FundamentalGroup Y y)) (x : X) :
    IsCyclic (FundamentalGroup X x) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  let : IsCyclic (End (E.functor.obj (FundamentalGroupoid.mk x))) := by
    change IsCyclic (FundamentalGroup Y (e.toFun x))
    exact hY _
  exact isCyclic_of_injective (E.functor.mapEnd (FundamentalGroupoid.mk x)) E.functor.map_injective

/-- The fixed literal LoopCircle times R is cyclic on pi1. It is
identified with the genuine complete diagonal-period-one quotient, and
Mathlib covering monodromy supplies its actual loop group. -/
theorem cyclic_fundamentalGroup_open_cylinder (x : LoopCircle × ℝ) :
    IsCyclic (FundamentalGroup (LoopCircle × ℝ) x) := by
  let A := diagonal 1
  have hA : 2 < |Matrix.trace A.val| :=
    hyperbolic_of_positive_axis A axis isometry_axis 1 (by norm_num) (diagonal_axis 1)
  let : DiscreteTopology (Subgroup.zpowers A) := cyclic_discreteTopology A hA
  let : IsCancelSMul (Subgroup.zpowers A) ℍ := cyclic_isCancelSMul A hA
  have hL : translationLength A = 1 := by
    simpa only [A,abs_one] using translationLength_diagonal 1
  let ec : AddCircle (1:ℝ) ≃ₜ AddCircle (translationLength A) := by
    rw [hL]
    exact Homeomorph.refl _
  let em := (Homeomorph.prodCongr (Homeomorph.refl ℝ) ec).trans (quotientHomeomorph A hA).symm
  let e := ((Homeomorph.prodCongr loopCircleHomeomorphAddCircle (Homeomorph.refl ℝ)).trans
    (Homeomorph.prodComm (AddCircle (1:ℝ)) ℝ)).trans em
  apply cyclic_fundamentalGroup_of_homotopyEquiv e.toHomotopyEquiv ?_ x
  intro y
  obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective (Subgroup.zpowers A) y
  let : IsCyclic (Subgroup.zpowers A)ᵐᵒᵖ := cyclic_opposite _
  exact (Loops.fundamentalGroupEquiv (Subgroup.zpowers A) z).isCyclic.mpr inferInstance

/-- ANY contractible radial factor gives the same cyclic based loop
conclusion; in particular the genuine half-closed boundary cylinder is
included, without treating its boundary as an open plane. -/
theorem cyclic_fundamentalGroup_circle_contractible
    {T : Type u} [TopologicalSpace T] [ContractibleSpace T] (x : LoopCircle × T) :
    IsCyclic (FundamentalGroup (LoopCircle × T) x) := by
  obtain ⟨eT⟩ := ContractibleSpace.hequiv_unit T
  obtain ⟨eR⟩ := ContractibleSpace.hequiv_unit ℝ
  let e := (ContinuousMap.HomotopyEquiv.refl LoopCircle).prodCongr (eT.trans eR.symm)
  exact cyclic_fundamentalGroup_of_homotopyEquiv e cyclic_fundamentalGroup_open_cylinder x

/-- Source-exact half-closed physical-boundary cylinder. -/
theorem cyclic_fundamentalGroup_boundary_cylinder (x : LoopCircle × Ici (0:ℝ)) :
    IsCyclic (FundamentalGroup (LoopCircle × Ici (0:ℝ)) x) := by
  let : ContractibleSpace (Ici (0:ℝ)) := (convex_Ici (0:ℝ)).contractibleSpace ⟨0,by simp⟩
  exact cyclic_fundamentalGroup_circle_contractible x

end WP.V5.Stage1.CyclicFaces
