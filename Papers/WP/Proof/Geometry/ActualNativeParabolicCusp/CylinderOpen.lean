import Papers.WP.Proof.Geometry.ActualCyclicFaceFrontier.NativePoints
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.Charts
import Papers.WP.Proof.Geometry.HyperbolicCyclicPuncture
import Mathlib.Geometry.Manifold.HasGroupoid

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.NativeCusp
open Set _root_.Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.External.ShortLoopStraighteningGeometry WP.Critical.ShortConfiguration

/-- An actual open cylinder has genuine planar charts. This is only a
fixed ordinary topological identification, not a face metric model. -/
def openCylinderPuncture : (LoopCircle × ℝ) ≃ₜ {z : ℂ // z ≠ 0} :=
  ((Homeomorph.prodCongr loopCircleHomeomorphAddCircle (Homeomorph.refl ℝ)).trans
    (Homeomorph.prodComm (AddCircle (1:ℝ)) ℝ)).trans (cylinderPuncture 1 (by norm_num))

/-- Genuine planar IOD on actual chart domains makes an injection of a
boundaryless source cylinder into a two-dimensional manifold OPEN. -/
theorem cylinder_inclusion_isOpenMap
    {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y]
    [ChartedSpace (ℝ × ℝ) Y] (e : (LoopCircle × ℝ) ≃ₜ X)
    (i : X → Y) (hi : Continuous i) (hii : Function.Injective i) : IsOpenMap i := by
  let P := {z : ℂ // z ≠ 0}
  let : Nonempty P := ⟨⟨1,one_ne_zero⟩⟩
  let E : P → ℝ × ℝ := fun z => Complex.equivRealProdCLM z.val
  have hE : IsOpenEmbedding E := Complex.equivRealProdCLM.toHomeomorph.isOpenEmbedding.comp
    (isOpen_compl_singleton : IsOpen ({0}ᶜ : Set ℂ)).isOpenEmbedding_subtypeVal
  let : ChartedSpace (ℝ × ℝ) P := hE.singletonChartedSpace
  let ex : X ≃ₜ P := e.symm.trans openCylinderPuncture
  let : ChartedSpace (ℝ × ℝ) X := ex.symm.chartedSpace
  exact CollarInjectivity.charted_isOpenMap i hi hii

end WP.V5.Stage1.NativeCusp
