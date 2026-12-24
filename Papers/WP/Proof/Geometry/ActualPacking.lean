import Papers.WP.Proof.Geometry.ActualShortCorePacking
import Papers.WP.Proof.Geometry.FiniteAreaPrimitiveGeometry
import Papers.WP.Proof.Geometry.PackingLocalArea

noncomputable section
open scoped MatrixGroups UpperHalfPlane ENNReal
open Set Metric MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ActualSurface
open PrimitiveAxisBridge WP.Geometry.HyperbolicCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (hf : OrbitSurface.area Γ univ ≠ ⊤)

/-- The original thinCores filter has exactly its intended strict cutoff
on the complete actual finite spectrum. -/
theorem mem_actual_thinCores (c : Classes.Primitive Γ) :
    c ∈ thinCores (primitiveGeometryOfFiniteArea Γ hf) ↔
      Classes.length Γ c < 2 * epsilon := by
  change c ∈ (shortClassesOfFiniteArea Γ hf (2 * epsilon)).filter
    (fun d : Classes.Primitive Γ => Classes.length Γ d < 2 * epsilon) ↔ _
  rw [Finset.mem_filter]
  constructor
  · exact And.right
  · intro hc
    exact ⟨(mem_shortClassesOfFiniteArea Γ hf (2 * epsilon) c).mpr hc.le, hc⟩

/-- The original finite core list agrees with the independently derived
finite set of all actual length-defined short classes. -/
theorem actual_thinCores_eq_shortCoreClasses :
    thinCores (primitiveGeometryOfFiniteArea Γ hf) = shortCoreClasses Γ hf := by
  apply Finset.ext
  intro c
  exact (mem_actual_thinCores Γ hf c).trans (mem_shortCoreClasses Γ hf c).symm

/-- Literal identity of the original metric tube with the actual class
collar used to prove its area and disjointness. -/
theorem actual_coreCollar_eq (c : Classes.Primitive Γ) :
    coreCollar (primitiveGeometryOfFiniteArea Γ hf) c = classCollar Γ c := rfl

/-- A common actual implementation of all seven original PackingClassics
fields on the same complete finite-area quotient and the same actual
primitive classes. The only premises are the normal discrete free action
and finiteness of its genuine hyperbolic area. -/
theorem packingClassicsOfFiniteArea :
    PackingClassics (quotientSurface Γ hf) (primitiveGeometryOfFiniteArea Γ hf) where
  complete_domain := rfl
  plane_disk_area := WP.Geometry.HyperbolicArea.volume_ball
  embedded_disk_area := QuotientSurface.embedded_disk_area (quotientSurface Γ hf) rfl
  thin_classification := by
    intro c hc
    have hn : ¬ Classes.length Γ c < 2 * epsilon :=
      fun h => hc ((mem_actual_thinCores Γ hf c).mpr h)
    exact class_meets_thick_of_not_short Γ hf c (not_lt.mp hn)
  collars_measurable := WP.External.HyperbolicPacking.collars_measurable _
  collars_disjoint := by
    intro c hc d hd hne
    exact classCollars_disjoint_of_short Γ c d ((mem_actual_thinCores Γ hf c).mp hc)
      ((mem_actual_thinCores Γ hf d).mp hd) hne
  collar_area := by
    intro c hc
    exact classCollar_area_of_short Γ c ((mem_actual_thinCores Γ hf c).mp hc)

/-- The original quantity/area inequality now holds for the original
thinCores of the constructed actual PrimitiveGeometry. -/
theorem actual_thinCores_card_area_bound :
    ((thinCores (primitiveGeometryOfFiniteArea Γ hf)).card : ℝ) *
      (4 / Real.cosh epsilon) ≤ ((quotientSurface Γ hf).area univ).toReal := by
  rw [actual_thinCores_eq_shortCoreClasses]
  exact shortCoreClasses_card_area_bound Γ hf

end WP.Geometry.HyperbolicModel.ActualSurface
