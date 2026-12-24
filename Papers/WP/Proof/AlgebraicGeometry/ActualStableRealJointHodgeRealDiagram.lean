import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeCutoff

/-! Real and imaginary coordinates for top forms on the actual joint atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale WP.Geometry.Cohomology

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)
local notation "D" => Pieces.diagram (R₀)
local notation "C" => Pieces.realDiagram (R₀)

def realMap : OpenSmoothChartMap (C) (D) where
  onIndex := id
  onArrow := id
  onChart _ := complexify d
  mapsChart _ _ h := h
  smooth _ := (complexify d).contDiff.contDiffOn
  source_eq _ := rfl
  target_eq _ := rfl
  mapsOverlap _ _ h := h
  commutes _ _ _ := ((complexify d).apply_symm_apply _).symm

/-- The pullback is closed because the actual smooth real charts have dimension 18. -/
def realClosed : (D).forms 18 →ₗ[ℝ] (Joint.charts st).C.closedForms 18 :=
  (realMap.pullbackFormLinear 18).codRestrict ((C).closedForms 18) fun α => by
    apply LinearMap.mem_ker.mpr
    apply (C).forms_eq_zero_of_finrank_lt
    change Module.finrank ℝ (Fin (2 * d) → ℝ) < 19
    rw [Module.finrank_pi,Fintype.card_fin]
    decide

theorem realClosed_apply (α : (D).forms 18) (i : Idx) (z : RealModel d)
    (v : Fin 18 → RealModel d) :
    (realClosed α).val.val i z v = α.val i (complexify d z) (complexify d ∘ v) := by
  change (realMap.pullbackForm α).val i z v = _
  by_cases hz : z ∈ (C).chart i
  · rw [realMap.pullbackForm_apply α i hz]
    change ((α.val i (complexify d z)).compContinuousLinearMap
      (fderiv ℝ (⇑(complexify d)) z)) v = _
    rw [(complexify d).hasFDerivAt.fderiv]
    rfl
  · have hc : complexify d z ∉ (D).chart i := hz
    rw [(realMap.pullbackForm α).property.2.1 i z hz,α.property.2.1 i _ hc]
    rfl

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
