import Papers.WP.Proof.External.Classical.ActualSectionPowersOnChart

/-! On reduced support a coordinate either vanishes or frames the line
on a smaller open meeting that support. -/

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


local notation "O" => unit W

theorem unit_section_comp (a b : (O).over U ⟶ (O).over U) :
    @Eq Γ(W, U) (unitSectionEquiv W (O) U (a ≫ b))
      ((show Γ(W, U) from unitSectionEquiv W (O) U a) *
        (show Γ(W, U) from unitSectionEquiv W (O) U b)) := by
  let f : Γ(W, U) →ₗ[Γ(W, U)] Γ(W, U) := (b.val.app (op (Over.mk (𝟙 U)))).hom
  let z : Γ(W, U) := unitSectionEquiv W (O) U a
  change f z = z • f 1
  rw [← f.map_smul, smul_eq_mul, mul_one]

theorem frame_of_unit_ratio (e : F.over U ≅ (O).over U) (s : F ⟶ (O))
    (h : IsUnit (inverseChartRatio e s)) : IsIso (s.over U) := by
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
  let a := e.inv ≫ s.over U
  let r := (unitSectionEquiv W (O) U).symm b
  have ha : a ≫ r = 𝟙 _ := by
    apply (unitSectionEquiv W (O) U).injective
    rw [unit_section_comp, show unitSectionEquiv W (O) U r = b from Equiv.apply_symm_apply _ _]
    exact hb
  have hr : r ≫ a = 𝟙 _ := by
    apply (unitSectionEquiv W (O) U).injective
    rw [unit_section_comp, show unitSectionEquiv W (O) U r = b from Equiv.apply_symm_apply _ _,
      mul_comm]
    exact hb
  let _ : IsIso a := ⟨r, ha, hr⟩
  have he : s.over U = e.hom ≫ a := (Iso.hom_inv_id_assoc e _).symm
  rw [he]
  infer_instance

theorem coordinate_cases [IsReduced T] (t : T ⟶ W)
    (e : F.over U ≅ (O).over U) (s : F ⟶ (O)) :
    t.app U (inverseChartRatio e s) = 0 ∨
      ∃ V : W.Opens, Nonempty (t ⁻¹ᵁ V) ∧ IsIso (s.over V) := by
  by_cases h : t.app U (inverseChartRatio e s) = 0
  · exact Or.inl h
  right
  let a := inverseChartRatio e s
  let V := W.basicOpen a
  have hv : t ⁻¹ᵁ V ≠ ⊥ := by
    rw [show V = W.basicOpen a from rfl, Scheme.preimage_basicOpen, ne_eq,
      basicOpen_eq_bot_iff]
    exact h
  have k : V ≤ U := W.basicOpen_le a
  refine ⟨V, ?_, frame_of_unit_ratio (restrictedFrame W F e k) s ?_⟩
  · by_contra hn
    exact hv (SetLike.ext' (Set.not_nonempty_iff_eq_empty.mp
      (fun h' => hn (Set.nonempty_coe_sort.mpr h'))))
  · rw [inverseChartRatio_shrink]
    exact W.toRingedSpace.isUnit_res_basicOpen a

end GradedSections
end WP.NefFoundations
