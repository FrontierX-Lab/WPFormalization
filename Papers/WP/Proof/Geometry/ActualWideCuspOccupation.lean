import Papers.WP.Proof.Geometry.CanonicalUnitCuspTrimming

/-! Actual finite-area cusp occupation for the full circumference range
used in (20.5). The normalization is by the same complete surface area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Geometry.HyperbolicCusps

open Set Function MeasureTheory HyperbolicModel HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups ENNReal Pointwise

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every open standard cusp tail of circumference at most two has that
exact area in its original complete quotient, even if the latter has
infinite area. -/
theorem actual_standard_cusp_tail_area (P : SL(2, ℝ)) (γ : primitiveParabolics Γ)
    (hFrame : inFrame P γ.val = unipotent 1 ∨ inFrame P γ.val = -unipotent 1)
    (b : ℝ) (hb : 0 < b) (hb2 : b ≤ 2) :
    OrbitSurface.area Γ
      (OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 (1 / b))) =
      ENNReal.ofReal b := by
  let Y := 1 / b
  have hY : 1 / 2 ≤ Y := (le_div_iff₀ hb).mpr (by linarith)
  have hY0 : 0 < Y := by linarith
  have hInj := actual_wide_cusp_period_injective Γ P γ.val γ.property hFrame Y hY
  have hMeas : MeasurableSet ((fun z : ℍ => P • z) '' horoballStrip 1 Y) :=
    (Homeomorph.smul P : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_horoballStrip 1 Y)
  change OrbitSurface.area Γ
    (OrbitSurface.projection Γ '' ((fun z : ℍ => P • z) '' horoballStrip 1 Y)) = _
  rw [OrbitSurface.area_image Γ hMeas hInj]
  change volume (Matrix.SpecialLinearGroup.mapGL ℝ P • horoballStrip 1 Y) = _
  rw [measure_smul, volume_horoballStrip 1 Y hY0]
  simp [Y]

/-- The entire actual union of open `b`-cusp tails has area `b` times the
number of original cusps. This holds simultaneously for the same unit
frames and every `0 < b ≤ 2`. Consequently a uniform area root lies in
the union with exactly the normalized area fraction. -/
theorem actual_finite_area_cusp_occupation (hFin : OrbitSurface.area Γ univ ≠ ⊤) :
    ∃ g : ParabolicCuspClass Γ → primitiveParabolics Γ,
      ∃ P : ParabolicCuspClass Γ → SL(2, ℝ),
      (∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c) ∧
      (∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1) ∧
      ∀ b : ℝ, 0 < b → b ≤ 2 →
        let C (c : ParabolicCuspClass Γ) :=
          OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (1 / b))
        let Ω := ⋃ c, C c
        let μ := OrbitSurface.area Γ
        μ Ω = ENNReal.ofReal (b * Nat.card (ParabolicCuspClass Γ)) ∧
        ((μ univ)⁻¹ • μ) Ω =
          (μ univ)⁻¹ * ENNReal.ofReal (b * Nat.card (ParabolicCuspClass Γ)) := by
  classical
  choose g P hClass hFrame using exists_unit_cusp_class_frame Γ
  refine ⟨g, P, hClass, hFrame, ?_⟩
  intro b hb hb2
  dsimp only
  let Y := 1 / b
  let C (c : ParabolicCuspClass Γ) :=
    OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 Y)
  let μ := OrbitSurface.area Γ
  have hY : 1 / 2 ≤ Y := (le_div_iff₀ hb).mpr (by linarith)
  let : Finite (ParabolicCuspClass Γ) := finite_parabolicCuspClass Γ hFin
  let : Fintype (ParabolicCuspClass Γ) := Fintype.ofFinite _
  have hi (c : ParabolicCuspClass Γ) := actual_wide_cusp_period_injective Γ (P c)
    (g c).val (g c).property (hFrame c) Y hY
  have hS (c : ParabolicCuspClass Γ) :
      MeasurableSet (((fun z : ℍ => P c • z)) '' horoballStrip 1 Y) :=
    (Homeomorph.smul (P c) : ℍ ≃ₜ ℍ).measurableEmbedding.measurableSet_image.mpr
      (measurableSet_horoballStrip 1 Y)
  have hC (c : ParabolicCuspClass Γ) : MeasurableSet (C c) :=
    (hS c).image_of_continuousOn_injOn (OrbitSurface.continuous_projection Γ).continuousOn (hi c)
  have hPair : Pairwise (Disjoint on C) := by
    intro c d hcd
    apply actual_distinct_wide_cusp_disjoint Γ (P c) (P d) _ _
      (g c).property (g d).property (hFrame c) (hFrame d) _ Y hY
    intro he
    have h := (parabolicCuspClass_eq_iff Γ (g c) (g d)).mpr he
    rw [hClass c, hClass d] at h
    exact hcd h
  have hEach (c : ParabolicCuspClass Γ) : μ (C c) = ENNReal.ofReal b :=
    actual_standard_cusp_tail_area Γ (P c) (g c) (hFrame c) b hb hb2
  have hSum : μ (⋃ c, C c) = ENNReal.ofReal (b * Nat.card (ParabolicCuspClass Γ)) := by
    rw [measure_iUnion hPair hC]
    simp_rw [hEach]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  refine ⟨hSum, ?_⟩
  change ((μ univ)⁻¹ • μ) (⋃ c, C c) = _
  rw [Measure.smul_apply, hSum]
  rfl

end WP.Geometry.HyperbolicCusps
