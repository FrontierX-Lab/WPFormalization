import Papers.WP.Proof.RandomGeometry.V5BCNative.TriangleCycle.PlaneCycle

/-! Restrict the explicit determinant-one plane cycle to the actual closed
0,1,infinity ideal triangle. All membership and inverse identities are
proved, with no assumed decoder or chosen triangle isometry. -/
noncomputable section
open scoped UpperHalfPlane
open MeasureTheory Set
namespace WP.V5.Brownian.BC.CyclicReroot
open WP.V5.Brownian.BC.Geometry WP.Geometry.HyperbolicGaussBonnet

theorem triangleRegion_iff (z : ℍ) : z ∈ triangleRegion ↔
    0 ≤ z.re ∧ z.re ≤ 1 ∧ z.re ≤ Complex.normSq (z : ℂ) := by
  norm_num [triangleRegion,closedSemiIdealTriangle,Complex.normSq_apply]
  intro h0 h1
  constructor <;> intro hN <;> nlinarith

theorem planeTriangleCycle_mem (z : ℍ) (hz : z ∈ triangleRegion) :
    planeTriangleCycle z ∈ triangleRegion := by
  rw [triangleRegion_iff] at hz ⊢
  rw [planeTriangleCycle_re,planeTriangleCycle_normSq]
  have hn : 0 < Complex.normSq (z : ℂ) := Complex.normSq_pos.mpr z.ne_zero
  refine ⟨div_nonneg (by linarith [hz.2.2]) (le_of_lt hn),?_,?_⟩
  · apply (div_le_iff₀ hn).mpr
    linarith [hz.1]
  · apply (div_le_div_iff_of_pos_right hn).mpr
    linarith [hz.2.1]

theorem planeTriangleCycle_region_preimage : planeTriangleCycle ⁻¹' triangleRegion = triangleRegion := by
  ext z
  change planeTriangleCycle z ∈ triangleRegion ↔ z ∈ triangleRegion
  constructor
  · intro h
    have h2 := planeTriangleCycle_mem _ h
    have h3 := planeTriangleCycle_mem _ h2
    simpa only [planeTriangleCycle_thrice] using h3
  · exact planeTriangleCycle_mem z

def triangleCycle : Triangle ≃ Triangle where
  toFun z := ⟨planeTriangleCycle z.val,planeTriangleCycle_mem z.val z.property⟩
  invFun z := ⟨planeTriangleCycle (planeTriangleCycle z.val),
    planeTriangleCycle_mem _ (planeTriangleCycle_mem z.val z.property)⟩
  left_inv z := Subtype.ext (planeTriangleCycle_thrice z.val)
  right_inv z := Subtype.ext (planeTriangleCycle_thrice z.val)

theorem triangleCycle_coe (z : Triangle) : (triangleCycle z).val = planeTriangleCycle z.val := rfl

theorem triangleCycle_isometry : Isometry triangleCycle := by
  apply Isometry.of_dist_eq
  intro z w
  exact planeTriangleCycle_isometry.dist_eq z.val w.val

theorem triangleCycle_symm_isometry : Isometry triangleCycle.symm := by
  apply Isometry.of_dist_eq
  intro z w
  exact (planeTriangleCycle_isometry.comp planeTriangleCycle_isometry).dist_eq z.val w.val

def triangleCycleMeasurableEquiv : Triangle ≃ᵐ Triangle where
  toEquiv := triangleCycle
  measurable_toFun := triangleCycle_isometry.continuous.measurable
  measurable_invFun := triangleCycle_symm_isometry.continuous.measurable

end WP.V5.Brownian.BC.CyclicReroot
