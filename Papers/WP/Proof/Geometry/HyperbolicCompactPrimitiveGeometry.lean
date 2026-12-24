import Papers.WP.Proof.Geometry.HyperbolicQuotientSurface

noncomputable section
open scoped UpperHalfPlane MatrixGroups Topology
open Set MeasureTheory
open WP.External.HyperbolicPacking

namespace WP.Geometry.HyperbolicModel.ActualSurface

open PrimitiveAxisBridge FreeLoops

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Compactness of the actual quotient implies finiteness of its existing
hyperbolic area measure, by the already proved local finite measure instance. -/
theorem area_finite_of_compact [CompactSpace (OrbitSurface Γ)] :
    OrbitSurface.area Γ univ ≠ ⊤ := (isCompact_univ.measure_lt_top).ne

/-- The original complete quotient-surface structure for the actual compact
quotient, with finite area derived and no separate area-finiteness premise. -/
def compactQuotientSurface [CompactSpace (OrbitSurface Γ)] : QuotientSurface :=
  quotientSurface Γ (area_finite_of_compact Γ)

/-- In the explicitly compact-surface special case, all original
PrimitiveGeometry fields now have a common actual implementation, including
all primitive axes and the exact finite short spectrum. The actual finite-area
noncompact case still needs the missing compact-core/thin-end argument. -/
def primitiveGeometryOfCompactSurface [CompactSpace (OrbitSurface Γ)]
    (hfinite : OrbitSurface.area Γ univ ≠ ⊤) : PrimitiveGeometry (quotientSurface Γ hfinite) where
  Primitive := Classes.Primitive Γ
  representative := Classes.representative Γ
  classOf := Classes.classOf Γ
  class_representative := Classes.class_representative Γ
  class_eq_iff := Classes.class_eq_iff Γ
  period_class := Classes.period_class Γ
  trace_class := Classes.trace_class Γ
  short := shortClassesOfCompactSurface Γ
  mem_short := mem_shortClassesOfCompactSurface Γ

/-- The compact implementation's primitive class is exactly the existing
actual unoriented primitive conjugacy quotient. -/
@[simp] theorem primitiveGeometry_primitive [CompactSpace (OrbitSurface Γ)]
    (hfinite : OrbitSurface.area Γ univ ≠ ⊤) :
    (primitiveGeometryOfCompactSurface Γ hfinite).Primitive = Classes.Primitive Γ := rfl

@[simp] theorem primitiveGeometry_length [CompactSpace (OrbitSurface Γ)]
    (hfinite : OrbitSurface.area Γ univ ≠ ⊤) (c : Classes.Primitive Γ) :
    (primitiveGeometryOfCompactSurface Γ hfinite).length c = Classes.length Γ c := rfl

@[simp] theorem primitiveGeometry_trace [CompactSpace (OrbitSurface Γ)]
    (hfinite : OrbitSurface.area Γ univ ≠ ⊤) (c : Classes.Primitive Γ) :
    (primitiveGeometryOfCompactSurface Γ hfinite).trace c = Classes.trace Γ c := rfl

/-- Both original structures use the same actual quotient surface, and the
entire finite short list has exactly the original length-only membership. -/
theorem compact_mem_short [CompactSpace (OrbitSurface Γ)]
    (L : ℝ) (c : Classes.Primitive Γ) :
    c ∈ (primitiveGeometryOfCompactSurface Γ (area_finite_of_compact Γ)).short L ↔
      (Classes.representative Γ c).period ≤ L :=
  (primitiveGeometryOfCompactSurface Γ (area_finite_of_compact Γ)).mem_short L c

end WP.Geometry.HyperbolicModel.ActualSurface
