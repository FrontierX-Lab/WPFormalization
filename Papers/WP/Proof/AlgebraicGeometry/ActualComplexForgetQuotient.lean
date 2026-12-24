import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetRefinement

/-! Pass between the original de Rham complex and its open restrictions on arrows. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Cohomology Filter
open scoped _root_.Topology ContDiff

variable {I J A B E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C : OpenSmoothChartArrows I A E} {D : OpenSmoothChartArrows J B F}

namespace LocalMap

variable (L : LocalMap C D)

theorem restrict_val {n : ℕ} (a : C.forms n) : (L.restrict.pullbackForm a).val = a.val := by
  funext i x
  by_cases h : x ∈ C.chart i
  · rw [L.restrict.pullbackForm_apply _ _ (show x ∈ L.refined.chart i from h)]
    change (a.val i x).compContinuousLinearMap (fderiv ℝ id x) = _
    rw [fderiv_id]
    rfl
  exact ((L.restrict.pullbackForm a).property.2.1 i x h).trans (a.property.2.1 i x h).symm

theorem restrict_bijective (n : ℕ) :
    Function.Bijective (L.restrict.pullbackForm (n := n)) := by
  constructor
  · intro a b h
    apply Subtype.ext
    rw [← L.restrict_val a, ← L.restrict_val b, h]
  · intro a
    let b : C.forms n := ⟨a.val,by rw [← L.forms_eq]; exact a.property⟩
    exact ⟨b,Subtype.ext (L.restrict_val b)⟩

theorem closed_bijective (n : ℕ) : Function.Bijective (L.restrict.pullbackClosed n) := by
  constructor
  · exact fun a b h => Subtype.ext ((L.restrict_bijective _).1 (congrArg Subtype.val h))
  intro z
  obtain ⟨a,ha⟩ := (L.restrict_bijective _).2 z.val
  have hc : a ∈ C.closedForms n := by
    change C.differential n a = 0
    apply (L.restrict_bijective _).1
    rw [← L.restrict.differential_pullbackForm,ha,z.property]
    exact (L.restrict.pullbackFormLinear (n + 1)).map_zero.symm
  exact ⟨⟨a,hc⟩,Subtype.ext ha⟩

theorem reflect_exact {n : ℕ} (z : C.closedForms n)
    (hz : L.restrict.pullbackClosed n z ∈ L.refined.exactForms n) : z ∈ C.exactForms n := by
  cases n with
  | zero =>
    rw [L.refined.exactForms_zero,Submodule.mem_bot] at hz
    rw [C.exactForms_zero,Submodule.mem_bot]
    exact (L.closed_bijective _).1 (hz.trans (map_zero _).symm)
  | succ n =>
    rw [L.refined.exactForms_succ] at hz
    obtain ⟨a,ha⟩ := hz
    obtain ⟨b,rfl⟩ := (L.restrict_bijective _).2 a
    rw [C.exactForms_succ]
    refine ⟨b, Subtype.ext ((L.restrict_bijective _).1 ?_)⟩
    change L.restrict.pullbackForm (C.differential n b) = L.restrict.pullbackForm z.val
    rw [← L.restrict.differential_pullbackForm]
    exact congrArg Subtype.val ha

theorem quotient_bijective (n : ℕ) : Function.Bijective (L.restrict.pullbackQuotient n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro q
    refine Submodule.Quotient.induction_on (C.exactForms n) q ?_
    intro z h
    exact (Submodule.Quotient.mk_eq_zero _).mpr (L.reflect_exact z
      ((Submodule.Quotient.mk_eq_zero _).mp h))
  intro q
  refine Submodule.Quotient.induction_on (L.refined.exactForms n) q ?_
  intro z
  obtain ⟨a,rfl⟩ := (L.closed_bijective n).2 z
  exact ⟨_,L.restrict.pullbackQuotient_mk a⟩

end LocalMap

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
