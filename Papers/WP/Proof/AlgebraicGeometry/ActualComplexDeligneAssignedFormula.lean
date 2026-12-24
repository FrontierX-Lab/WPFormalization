import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneAssignedDisks

/-! The label assignments and regular part of the quotient suffice for the metric energy law. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

open WP.AlgebraicGeometry.MarkedCurves.Deligne
open WP.AlgebraicGeometry.MarkedCurves.Deligne.Symbol

local notation "ground" => Spec (CommRingCat.of ℂ)

namespace FibreIntegral.Plane

variable {ι : Type} [Fintype ι] {C : Cover ι}
    {g n k l a b : ℕ} {F : StableMarkedCurveFamily ground g n}
    {x : Triple F} {p q : Data x k l} {D : Cut F 3 a} {E : Cut F 2 b}
    {V : Type} [AddCommGroup V] [Module ℝ V]
    {T : Tests C V} {Ω : ι → ℂ → ℝ} {s s' t : V}

variable {m : ι → ℂ → ℝ}

theorem formula_of_assignments
    (h₀ : Assigned true C m (T.value t) (T.value (s - s')) p q D)
    (h₁ : Assigned false C m (T.value t) (T.value (s - s')) p q E)
    (hd : Disjoint (Set.range h₀.label) (Set.range h₁.label))
    (hm : ∀ i, ContDiff ℝ ∞ (m i)) (hΩ : ∀ i, Ω i = dd (m i))
    (hu : ∀ i, i ∉ Set.range h₀.label → i ∉ Set.range h₁.label →
      ∀ z ∈ tsupport (C.weight i i), ReadsUnit (m i) (T.value t i) z) :
    Nonempty (SlidingFormula T Ω p q D E s s' t) := by
  obtain ⟨B,J,hJ,hB,hj⟩ := h₀.disks
  obtain ⟨L,K,hK,hL,hk⟩ := h₁.disks
  refine ⟨⟨B,L,J,K,?_,hB,hL⟩⟩
  intro i
  rw [← hJ,← hK] at hd hu
  by_cases hi : i ∈ Set.range J.label
  · have hn := Set.disjoint_left.mp hd hi
    obtain ⟨j,rfl⟩ := hi
    obtain ⟨P,S,hP,ha,hh⟩ := hj j
    refine ha.correction (hm _) (T.smooth t _) (hΩ _) (B.piece j).positive hP hh ?_
    have hi : Function.Injective J.label := hJ.symm ▸ h₀.label.injective
    intro z _
    rw [Pi.sub_apply,J.density_at hi,K.density_outside hn,sub_zero]
    rfl
  by_cases hi' : i ∈ Set.range K.label
  · obtain ⟨j,rfl⟩ := hi'
    obtain ⟨P,S,hP,ha,hh⟩ := hk j
    refine ha.correction (hm _) (T.smooth t _) (hΩ _) (L.piece j).positive hP hh ?_
    have hk' : Function.Injective K.label := hK.symm ▸ h₁.label.injective
    intro z _
    rw [Pi.sub_apply,J.density_outside hi,K.density_at hk',zero_sub]
    rfl
  refine correction_outside (hm i) (T.smooth t i) (hΩ i) (hu i hi hi') ?_
  intro z _
  rw [Pi.sub_apply,J.density_outside hi,K.density_outside hi',sub_zero]

end FibreIntegral.Plane

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
