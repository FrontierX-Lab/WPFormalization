import Papers.WP.Proof.External.Classical.ActualValuativeChartSaturation

/-! The ratios of two section frames are reciprocal in the function field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations

open NativeCuts


namespace GradedSections

variable {K ι : Type} [Field K]

open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.UnitPullback
open Bivariate
variable {W T : Scheme.{0}} {P F G H : W.Modules} {U : W.Opens}
  {q : W ⟶ Spec (CommRingCat.of K)}


variable {V : W.Opens}
    (e : F.over U ≅ (unit W).over U) (d : F.over V ≅ (unit W).over V)
    {s p : F ⟶ unit W}

theorem reciprocal_ratio (c : F.over U ≅ (unit W).over U)
    (hs : s.over U = e.hom) (hp : p.over U = c.hom) :
    inverseChartRatio e p * inverseChartRatio c s = 1 := by
  let g := c.inv ≫ e.hom
  let φ : Γ(W, U) →ₗ[Γ(W, U)] Γ(W, U) := (g.val.app (op (Over.mk (𝟙 U)))).hom
  let a : Γ(W, U) := unitSectionEquiv W (unit W) U (e.inv ≫ c.hom)
  have he : φ a = 1 := by
    change unitSectionEquiv W (unit W) U ((e.inv ≫ c.hom) ≫ c.inv ≫ e.hom) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id]
    rfl
  unfold inverseChartRatio
  rw [hp, hs]
  change a • φ 1 = 1
  rw [← φ.map_smul, smul_eq_mul, mul_one, he]

theorem ratio_germ_restrict [IsIntegral W] [Nonempty U] [Nonempty V] (h : V ≤ U)
    (p : F ⟶ unit W) :
    W.germToFunctionField V (inverseChartRatio (restrictedFrame W F e h) p) =
      W.germToFunctionField U (inverseChartRatio e p) := by
  rw [inverseChartRatio_shrink]
  exact ConcreteCategory.congr_hom
    (W.presheaf.germ_res (homOfLE h) (genericPoint W)
      (((genericPoint_spec W).mem_open_set_iff V.isOpen).mpr
        (by simpa using (inferInstance : Nonempty V)))) _

theorem ratio_germ_inverse [IsIntegral W] [Nonempty U] [Nonempty V]
    (hs : s.over U = e.hom) (hp : p.over V = d.hom) :
    W.germToFunctionField U (inverseChartRatio e p) *
      W.germToFunctionField V (inverseChartRatio d s) = 1 := by
  let D := U ⊓ V
  have hi : genericPoint W ∈ D :=
    ⟨((genericPoint_spec W).mem_open_set_iff U.isOpen).mpr
       (by simpa using (inferInstance : Nonempty U)),
     ((genericPoint_spec W).mem_open_set_iff V.isOpen).mpr
       (by simpa using (inferInstance : Nonempty V))⟩
  let _ : Nonempty D := ⟨⟨_, hi⟩⟩
  let h : D ≤ U := inf_le_left
  let k : D ≤ V := inf_le_right
  have hu : s.over D = (restrictedFrame W F e h).hom := by
    rw [← restrict_over W s h, hs]
    rfl
  have hv : p.over D = (restrictedFrame W F d k).hom := by
    rw [← restrict_over W p k, hp]
    rfl
  rw [← ratio_germ_restrict e h p, ← ratio_germ_restrict d k s, ← map_mul,
    reciprocal_ratio _ _ hu hv, map_one]

theorem ratio_germ_closed [IsIntegral T] (t : T ⟶ W)
    [Nonempty (t ⁻¹ᵁ U)] [Nonempty (t ⁻¹ᵁ V)]
    (hs : s.over U = e.hom) (hp : p.over V = d.hom) :
    T.germToFunctionField (t ⁻¹ᵁ U) (t.app U (inverseChartRatio e p)) *
      T.germToFunctionField (t ⁻¹ᵁ V) (t.app V (inverseChartRatio d s)) = 1 := by
  rw [← inverseChartRatio_pull, ← inverseChartRatio_pull]
  exact ratio_germ_inverse _ _ (pullInverseSection_frame t s e hs)
    (pullInverseSection_frame t p d hp)

end GradedSections
end WP.NefFoundations
