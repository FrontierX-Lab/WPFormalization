import Vendor.SurfaceClassification.CanonicalWords
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPMarkedHandleAdjointTests

/-! The signed boundary tape in the original closed orientable polygon
reads the original ordered marked handle product. -/

namespace WP.Topology.CanonicalOrientableEuler

open LeanEval.Topology.ClassificationOfSurfaces
open SurfaceCellComplex NormalForm
open WP.V5.GenuineChildCut

variable {G : Type*} [Group G]

/-- Use the original two labelled sides for each closed handle. -/
def actualClosedPolygonHandleAssignments {p : ℕ} (A B : Fin p → G) : OrientableEdge p 0 → G
  | .a k => A k
  | .b k => B k
  | .c k => Fin.elim0 k
  | .h k => Fin.elim0 k

/-- Read a signed dart in its positively traversed original boundary occurrence. -/
def actualClosedPolygonSignedValue {E : Type*} (f : E → G) : SignedDart E → G
  | .pos e => f e
  | .neg e => (f e)⁻¹

/-- For the clockwise puncture loop, inverse edge assignments on the
positively traversed tape give the actual ordered handle product. -/
theorem actualClosedPolygonSignedWord_inverse_product {p : ℕ} (A B : Fin p → G) :
    ((orientableBoundaryWord p 0).map (fun d =>
      (actualClosedPolygonSignedValue
        (actualClosedPolygonHandleAssignments (fun k => (A k)⁻¹) (fun k => (B k)⁻¹)) d)⁻¹)).prod =
      actualMarkedHandlePrefix A B (Fin.last p) := by
  let f := actualClosedPolygonHandleAssignments (fun k => (A k)⁻¹) (fun k => (B k)⁻¹)
  let eval := fun d => (actualClosedPolygonSignedValue f d)⁻¹
  have h (i : Fin p) :
      ((orientableHandleBlock (n := 0) i).map eval).prod =
        actualMarkedHandleWord (A i) (B i) := by
    simp only [orientableHandleBlock, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      eval, f, actualClosedPolygonSignedValue, actualClosedPolygonHandleAssignments, inv_inv,
      mul_one, actualMarkedHandleWord, mul_assoc]
  change ((orientableBoundaryWord p 0).map eval).prod = _
  unfold actualMarkedHandlePrefix
  rw [List.take_of_length_le (by simp)]
  simp only [orientableBoundaryWord, List.ofFn_zero, List.flatten_nil, List.append_nil,
    List.map_flatten, List.prod_flatten, List.map_ofFn]
  exact congrArg (fun t : Fin p → G => (List.ofFn t).prod) (funext h)

end WP.Topology.CanonicalOrientableEuler
