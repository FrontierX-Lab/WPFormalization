import Papers.WP.Proof.Geometry.UnitCuspGeometry
import Papers.WP.Proof.Geometry.CuspClassDeformations
import Papers.WP.Proof.Geometry.DiscreteDiagonalStabilizer

/-! The length-one cusp charts, their joint measurability, and formula
(21.1) on the original quotient for every actual parabolic cusp class. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Geometry.HyperbolicCusps

open Set Function MeasureTheory HyperbolicModel HyperbolicModel.Axial
open HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCollar
open scoped UpperHalfPlane MatrixGroups

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem unipotent_inverse_unit_width (q : ℝ) : (unipotent q)⁻¹ = unipotent (-q) := by
  apply Subtype.ext
  change Matrix.adjugate (unipotent q).val = (unipotent (-q)).val
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.adjugate_fin_two, unipotent]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem positive_cusp_width_normalize {d : ℝ} (hd : 0 < d)
    (P : SL(2, ℝ)) (g : Γ)
    (hForm : inFrame P g = unipotent d ∨ inFrame P g = -unipotent d) :
    inFrame (P * diagonal (Real.log d)) g = unipotent 1 ∨
      inFrame (P * diagonal (Real.log d)) g = -unipotent 1 := by
  let y := Real.log d
  let D := diagonal y
  have he : inFrame (P * D) (g : SL(2, ℝ)) = D⁻¹ * inFrame P g * D := by unfold inFrame; group
  have hh : (Real.exp (y / 2))⁻¹ ^ 2 * d = 1 := by
    rw [inv_pow, pow_two, ← Real.exp_add, add_halves]
    dsimp only [y]
    rw [Real.exp_log hd, inv_mul_cancel₀ hd.ne']
  have hn : D⁻¹ * unipotent d * D = unipotent 1 := by
    exact (diagonal_inverse_conjugate_unipotent y d).trans (congrArg unipotent hh)
  change inFrame (P * D) g = _ ∨ inFrame (P * D) g = _
  rw [he]
  rcases hForm with h | h
  · exact Or.inl (h ▸ hn)
  · exact Or.inr (by rw [h, mul_neg, neg_mul, hn])

/-- Every actual primitive parabolic class has an actual period-one frame.
The positive direction is chosen within the original unoriented class. -/
theorem exists_unit_cusp_class_frame (c : ParabolicCuspClass Γ) :
    ∃ g : primitiveParabolics Γ, ∃ P : SL(2, ℝ),
      Quotient.mk (parabolicCuspSetoid Γ) g = c ∧
      (inFrame P g.val = unipotent 1 ∨ inFrame P g.val = -unipotent 1) := by
  let g := cuspClassPrimitive Γ c
  let P := cuspClassFrame Γ c
  let d := cuspClassShift Γ c
  have hClass : Quotient.mk (parabolicCuspSetoid Γ) g = c := Quotient.out_eq c
  have h := cuspClassFrame_form Γ c
  change inFrame P g.val = unipotent d ∨ inFrame P g.val = -unipotent d at h
  rcases lt_or_gt_of_ne (cuspClassShift_ne_zero Γ c) with hn | hp
  · have hInv : (g.val)⁻¹ ∈ primitiveParabolics Γ := by
      refine ⟨inv_ne_one.mpr g.property.1, ?_, primitive_inverse g.val g.property.2.2⟩
      rw [Subgroup.coe_inv, Axial.Uniqueness.trace_inv]
      exact g.property.2.1
    let g' : primitiveParabolics Γ := ⟨g.val⁻¹, hInv⟩
    have hg' : (Quotient.mk (parabolicCuspSetoid Γ) g : ParabolicCuspClass Γ) =
        Quotient.mk (parabolicCuspSetoid Γ) g' :=
      (parabolicCuspClass_eq_iff Γ g g').mpr ⟨1, Or.inr (by simp [g'])⟩
    have h' : inFrame P g'.val = unipotent (-d) ∨ inFrame P g'.val = -unipotent (-d) := by
      have he : inFrame P g'.val = (inFrame P g.val)⁻¹ := by
        dsimp [g', inFrame]
        group
      rw [he]
      rcases h with hf | hf
      · exact Or.inl (hf ▸ unipotent_inverse_unit_width d)
      · exact Or.inr (by
          rw [hf, WP.Geometry.HyperbolicCollar.specialLinear_inv_neg, unipotent_inverse_unit_width])
    exact ⟨g', P * diagonal (Real.log (-d)), hg'.symm.trans hClass,
      positive_cusp_width_normalize Γ (neg_pos.mpr hn) P g'.val h'⟩
  · exact ⟨g, P * diagonal (Real.log d), hClass, positive_cusp_width_normalize Γ hp P g.val h⟩

private theorem unit_cusp_labels_nonconjugate
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (hClass : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    {c d : ParabolicCuspClass Γ} (hcd : c ≠ d) :
    ¬ ∃ b : Γ, (g d).val = b * (g c).val * b⁻¹ ∨
      (g d).val = b * (g c).val⁻¹ * b⁻¹ := by
  intro he
  have hh := (parabolicCuspClass_eq_iff Γ (g c) (g d)).mpr he
  rw [hClass c,hClass d] at hh
  exact hcd hh

/-- All original length-one open cusp collars admit embedded period charts
and are pairwise disjoint. Every primitive parabolic class is represented.
No finiteness of area or of the original cusp index is required. -/
theorem actual_complete_unit_cusp_charts :
    ∃ g : ParabolicCuspClass Γ → primitiveParabolics Γ,
      ∃ P : ParabolicCuspClass Γ → SL(2, ℝ),
        (∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c) ∧
        (∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
          inFrame (P c) (g c).val = -unipotent 1) ∧
        let S (c : ParabolicCuspClass Γ) := (fun z : ℍ => P c • z) '' horoballStrip 1 1
        let C (c : ParabolicCuspClass Γ) := OrbitSurface.projection Γ '' S c
        (∀ c, InjOn (OrbitSurface.projection Γ) (S c)) ∧
        Pairwise (Disjoint on C) ∧
        (∀ c, IsOpen (C c)) := by
  classical
  choose g P hClass hFrame using exists_unit_cusp_class_frame Γ
  refine ⟨g,P,hClass,hFrame,?_,?_,?_⟩
  · intro c
    exact actual_unit_cusp_period_injective Γ (P c) (g c).val (g c).property (hFrame c)
  · intro c d hcd
    exact actual_distinct_unit_cusp_disjoint Γ (P c) (P d) _ _ (g c).property (g d).property
      (hFrame c) (hFrame d) (unit_cusp_labels_nonconjugate Γ g hClass hcd)
  · intro c
    exact actual_unit_cusp_open Γ (P c) (g c).val (hFrame c)

/-- Area on the actual surface pushes to retained core area plus the exact
boundary arclengths of all of its actual length-one cusps, as in (21.1).
The charts are constructed from every original primitive cusp class. -/
theorem actual_complete_unit_cusp_projection_area :
    ∃ g : ParabolicCuspClass Γ → primitiveParabolics Γ,
      ∃ P : ParabolicCuspClass Γ → SL(2, ℝ),
      (∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c) ∧
      (∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
        inFrame (P c) (g c).val = -unipotent 1) ∧
      let C (c : ParabolicCuspClass Γ) :=
        OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)
      ∃ T : OrbitSurface Γ → OrbitSurface Γ,
        Measurable T ∧
        (∀ c z, z ∈ horoballStrip 1 1 →
          T (OrbitSurface.projection Γ (P c • z)) =
            physicalHorocyclePoint Γ (P c) 1 (by norm_num) z.re) ∧
        (∀ x, (∀ c, x ∉ C c) → T x = x) ∧
        range T = (⋃ c, C c)ᶜ ∧
        IsClosed ((⋃ c, C c)ᶜ) ∧
        Measure.map T (OrbitSurface.area Γ) =
          (OrbitSurface.area Γ).restrict (⋃ c, C c)ᶜ +
            Measure.sum (fun c => physicalHorocycleArclength Γ (P c) 1 1 (by norm_num)) := by
  classical
  obtain ⟨g,P,hClass,hFrame,hinj,hd,hOpen⟩ := actual_complete_unit_cusp_charts Γ
  let C (c : ParabolicCuspClass Γ) :=
    OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 1)
  have hDistinct := fun c d hcd => unit_cusp_labels_nonconjugate Γ g hClass (c := c) (d := d) hcd
  let : Countable (ParabolicCuspClass Γ) :=
    Function.Surjective.countable (f := Quotient.mk (parabolicCuspSetoid Γ)) Quotient.mk_surjective
  obtain ⟨T, hT, hVertical, hId, hArea⟩ := exists_actual_unit_cusp_projection Γ P hinj hd
  have hCl : IsClosed ((⋃ c, C c)ᶜ) := (isOpen_iUnion hOpen).isClosed_compl
  refine ⟨g, P, hClass, hFrame, T, hT, hVertical, hId, ?_, hCl, hArea⟩
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ ⋃ c, C c
    · obtain ⟨c, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion.mp hx
      rw [hVertical c z hz]
      intro hMem
      obtain ⟨d, hd'⟩ := mem_iUnion.mp hMem
      exact actual_unit_horocycle_outside_cusp Γ P g hFrame hDistinct c d z.re hd'
    · rw [hId x (fun c hc => hx (mem_iUnion.mpr ⟨c, hc⟩))]
      exact hx
  · intro x hx
    exact ⟨x, hId x (fun c hc => hx (mem_iUnion.mpr ⟨c, hc⟩))⟩

end WP.Geometry.HyperbolicCusps
