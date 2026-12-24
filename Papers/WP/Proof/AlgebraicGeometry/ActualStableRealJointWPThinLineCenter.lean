import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLineImage

/-! A retained label is the unique vanishing point of its centered coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology

open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet

open Smoothing Forget.Fibre.Jet Polynomial PencilSlice


attribute [local instance] PointedPrestableFamily.proper PointedPrestableFamily.lfp
  PointedPrestableFamily.flat ActualRelativeStandardNodeChart.coeffRing
  ActualRelativeStandardNodeChart.vEtale ActualRelativeStandardNodeChart.nEtale

local notation "o" => IsLocalRing.closedPoint ℂ

variable {S Z W : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)
local notation "p" => F.prestable.projection

variable (j : Z ⟶ F.prestable.curve) [IsOpenImmersion j] (m : Point Z) (i : Fin n)
    (hm : m ≫ j = (m ≫ j ≫ F.prestable.projection) ≫ F.prestable.marks i)
    (t : Point S → Point Z)
    (h₀ : PointLimit t (around (m ≫ j ≫ F.prestable.projection)) m)
    (h₁ : ∀ᶠ s in around (m ≫ j ≫ F.prestable.projection),
      t s ≫ j = s ≫ F.prestable.marks i)

include h₀ h₁ hm in
theorem centered_mark [IsAffine Z] (a : Point Z → ℂ)
    (hu : ∃ U ∈ around m, ∀ x ∈ U, ∀ y ∈ U, x ≫ j ≫ p = y ≫ j ≫ p →
      a x - a (t (x ≫ j ≫ p)) = a y - a (t (y ≫ j ≫ p)) → x = y) :
    ∀ᶠ y in around m, a y - a (t (y ≫ j ≫ p)) = 0 ↔ retained F j y := by
  obtain ⟨U,hU,h⟩ := hu
  have h' : ∀ᶠ y in around m, ∀ k, i ≠ k →
      y ≫ j ≠ (y ≫ j ≫ p) ≫ F.prestable.marks k := by
    rw [eventually_all]
    intro k
    by_cases hi : i = k
    · exact Eventually.of_forall fun _ hn => (hn hi).elim
    apply (avoid_mark F j m k ?_).mono
    · exact fun _ h _ => h
    refine Set.disjoint_left.mp (F.prestable.disjoint hi) ?_
    exact ⟨(m ≫ j ≫ p) o,congrArg (fun z : Point F.prestable.curve => z o) hm.symm⟩
  have hs := tendsto_around.mpr ((point_self m).comp (j ≫ p))
  have h₂ := (tendsto_around.mpr h₀).comp hs
  filter_upwards [hU,hs.eventually h₁,h₂.eventually hU,h'] with y hy he hy' h₃
  simp only [id_eq,Function.comp_apply] at he hy'
  have hh : t (y ≫ j ≫ p) ≫ j ≫ p = y ≫ j ≫ p := by
    rw [← Category.assoc (t _),he,Category.assoc (y ≫ j ≫ p),F.prestable.section_eq,
      Category.comp_id]
  constructor
  · intro hz
    have he' := h y hy (t (y ≫ j ≫ p)) hy' hh.symm (by rw [hh,sub_self,hz])
    exact ⟨i,(congrArg (fun z : Point Z => z ≫ j) he').trans he⟩
  rintro ⟨k,hk⟩
  have hik : i = k := Classical.byContradiction fun hi => h₃ k hi hk
  subst k
  exact sub_eq_zero.mpr (congrArg a ((cancel_mono j).mp (hk.trans he.symm)))

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Sheet
