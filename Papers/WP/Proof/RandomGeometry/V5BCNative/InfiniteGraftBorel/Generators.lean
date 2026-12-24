import Papers.WP.Proof.RandomGeometry.V5BCNative.InfiniteGraftBorel.Charts

/-! Every REAL leaf fold of the full graft is retained. The artificial
incoming root of each child is explicitly masked to1; no stub enters the group. -/
noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.InfiniteGraftBorel
open MeasureTheory Common VertexRoot StarAddressCompletion
open WP.V5.Brownian.BC.Geometry WP.V5.Local

def realChildGeneratorAt (c : Code) : Option (List Bool) → PSL2
  | none => 1
  | some q => CodeCoordinates.generatorAt c (some q)

def generatorAt (p : PatchShape) (d : Fibre p) : VertexAddress p → PSL2
  | .inl i => normalizingFrame p d * CodeCoordinates.generatorAt
      (VertexRoot.patchCode (fibreGraft p d)) (interiorAddress p i) * (normalizingFrame p d)⁻¹
  | .inr (j,a) => childPrefix p d j *
      realChildGeneratorAt ((fibreGraft p d).children j) a * (childPrefix p d j)⁻¹

@[fun_prop] theorem measurable_realChildGeneratorAt (a : Option (List Bool)) :
    Measurable (fun c : Code => realChildGeneratorAt c a) := by
  cases a with
  | none => exact measurable_const
  | some q => exact CodeCoordinates.measurable_generatorAt (some q)

@[fun_prop] theorem measurable_generatorAt (p : PatchShape) (a : VertexAddress p) :
    Measurable (fun d : Fibre p => generatorAt p d a) := by
  cases a with
  | inl i =>
    exact ((measurable_normalizingFrame p).mul
      ((CodeCoordinates.measurable_generatorAt (interiorAddress p i)).comp
        (measurable_fibrePatchCode p))).mul (measurable_normalizingFrame p).inv
  | inr a =>
    exact ((measurable_childPrefix p a.1).mul
      ((measurable_realChildGeneratorAt a.2).comp (measurable_fibreChild p a.1))).mul
      (measurable_childPrefix p a.1).inv

end WP.V5.Brownian.BC.InfiniteGraftBorel
