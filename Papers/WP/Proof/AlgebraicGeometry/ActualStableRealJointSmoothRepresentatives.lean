import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalSlices
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointTrinion

/-! Actual smooth representatives and gauge jumps on all boundary-length slices. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)


/-- A smooth representative of the logarithmic class on the compactification. -/
def smoothCusp : FormTwo hr :=
  (2 * Real.pi ^ 2) • cotangentForm (logarithmicConnection hr)

def smoothCuspLaw : CuspLaw hr (smoothCusp hr) :=
  (logarithmicConnection hr).gaugePotential.scale _

theorem smoothRepresentatives : CuspRepresentatives :=
  fun _ _ hs => ⟨smoothCusp hs,⟨smoothCuspLaw hs⟩⟩

/-- The representative obtained by adding the actual marked curvature forms. -/
def smoothSlice (L : Fin n → ℝ) : FormTwo hr :=
  smoothCusp hr + ∑ i, (L i ^ 2 / 2) • cotangentForm (connections hr i)

def smoothSliceLaw (L : Fin n → ℝ) : SliceLaw hr (smoothCusp hr) (smoothSlice hr L) L := by
  let W : FormTwo hr := ∑ i, (L i ^ 2 / 2) • cotangentForm (connections hr i)
  have h : (smoothSlice hr L).val - (smoothCusp hr).val =
      ∑ i, (L i ^ 2 / 2) • (connections hr i).curvature := by
    change (smoothCusp hr).val + W.val - (smoothCusp hr).val = _
    rw [add_sub_cancel_left]
    unfold W
    rw [Submodule.coe_sum]
    rfl
  rw [SliceLaw,h]
  exact (exists_weighted_cotangent_potential (connections hr) (fun i => L i ^ 2 / 2)).some

theorem smooth_classes_atlas : OnJointAtlas (jointClasses smoothRepresentatives) :=
  jointClasses_atlas smoothRepresentatives

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
