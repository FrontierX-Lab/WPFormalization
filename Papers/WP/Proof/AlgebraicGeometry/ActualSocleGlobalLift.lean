import Papers.WP.Proof.AlgebraicGeometry.ActualSocleLocalToGlobal

/-! Global flat finite type lift of an affine scheme with local flat lifts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift

variable {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
    (x : A)

local notation "R" => A ⧸ Ideal.span (singleton x : Set A)
local notation "m" => IsLocalRing.maximalIdeal A

variable [IsArtinianRing A]

set_option maxSynthPendingDepth 8 in
theorem affine_result (hx : x ≠ 0) (hm : x ∈ m)
    (hk : ∀ a ∈ m, a * x = 0) [Algebra R B] [IsScalarTower A R B]
    [Module.Flat R B] [Algebra.FiniteType R B]
    (h : LocalLifts x B) :
    ∃ (Z : Scheme.{0}) (p : Z ⟶ Spec (CommRingCat.of A)) (i : Spec (CommRingCat.of B) ⟶ Z),
      IsAffine Z ∧ Flat p ∧ LocallyOfFiniteType p ∧
      IsPullback i (Spec.algebraMap R B) p (sp (Ideal.Quotient.mk (Ideal.span {x}))) := by
  let _ : Algebra.FiniteType A B := Algebra.FiniteType.trans (S := R)
    (inferInstanceAs (Algebra.FiniteType A R)) (inferInstanceAs (Algebra.FiniteType R B))
  obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A B)
  have hJ : algebraMap A (MvPolynomial (Fin n) A) x ∈ RingHom.ker p := by
    rw [RingHom.mem_ker, p.commutes, IsScalarTower.algebraMap_apply A R B]
    change algebraMap R B (Ideal.Quotient.mk _ x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x)), map_zero]
  obtain ⟨d, hd⟩ := global_functional x hx hk h p hJ
  obtain ⟨C, _, _, _, _, g, hg, hg'⟩ := lift_by_relations x hm hk p hp hJ d hd
  have he : g.toRingHom.comp (algebraMap A C) =
      (algebraMap R B).comp (Ideal.Quotient.mk (Ideal.span {x})) := by
    ext a
    exact (g.commutes a).trans (IsScalarTower.algebraMap_apply A R B a)
  exact ⟨_, sp (algebraMap A C), sp g.toRingHom, inferInstance,
    (HasRingHomProperty.Spec_iff (P := @Flat)).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance),
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
      (RingHom.finiteType_algebraMap.mpr inferInstance),
    quotient_pullback _ _ _ _ he hg hg'⟩

end WP.AlgebraicGeometry.MarkedCurves.SocleLift
