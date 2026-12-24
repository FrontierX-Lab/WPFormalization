import Papers.WP.Proof.AlgebraicGeometry.ActualConductorCechEuler

/-! The Euler characteristic of a two-term complex under an injective change in degree zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false



namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

variable {K V X W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup X] [Module K X] [AddCommGroup W] [Module K W]

/-- The change in the Euler characteristic is the codimension of the new domain. -/
theorem change_domain (d : X →ₗ[K] W) (f : V →ₗ[K] X) (hf : Function.Injective f)
    [FiniteDimensional K (ker d)] [FiniteDimensional K (W ⧸ range d)]
    [FiniteDimensional K (X ⧸ range f)] :
    finrank K (ker d) + finrank K (W ⧸ range (d.comp f)) =
      finrank K (ker (d.comp f)) + finrank K (W ⧸ range d) + finrank K (X ⧸ range f) := by
  let a := (f.comp (ker (d.comp f)).subtype).codRestrict (ker d) (fun x => x.property)
  let b := (range f).mkQ.comp (ker d).subtype
  let c := (range f).mapQ (range (d.comp f)) d (by
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩)
  let e := (range (d.comp f)).mapQ (range d) (LinearMap.id : W →ₗ[K] W) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, rfl⟩)
  have ha : Function.Injective a := fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h))
  have hab : Function.Exact a b := by
    intro x
    change Submodule.Quotient.mk x.val = (0 : X ⧸ range f) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨⟨y, show d (f y) = 0 by rw [hy]; exact x.property⟩, Subtype.ext hy⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, rfl⟩
  have hbc : Function.Exact b c := by
    intro y
    obtain ⟨x, rfl⟩ := (range f).mkQ_surjective y
    change Submodule.Quotient.mk (d x) = (0 : W ⧸ range (d.comp f)) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨v, hv⟩
      refine ⟨⟨x - f v, show d (x - f v) = 0 from (map_sub d _ _).trans
        (sub_eq_zero.mpr hv.symm)⟩, ?_⟩
      change (range f).mkQ (x - f v) = _
      rw [map_sub, show (range f).mkQ (f v) = 0 from
        (Submodule.Quotient.mk_eq_zero _).mpr ⟨v, rfl⟩, sub_zero]
    · rintro ⟨z, hz⟩
      obtain ⟨v, hv⟩ : z.val - x ∈ range f := (Submodule.Quotient.mk_eq_zero _).mp
        ((map_sub (range f).mkQ _ _).trans (sub_eq_zero.mpr hz))
      refine ⟨-v, ?_⟩
      change d (f (-v)) = d x
      rw [map_neg, hv, map_neg, map_sub, show d z.val = 0 from z.property, zero_sub, neg_neg]
  have hce : Function.Exact c e := by
    intro y
    obtain ⟨w, rfl⟩ := (range (d.comp f)).mkQ_surjective y
    change Submodule.Quotient.mk w = (0 : W ⧸ range d) ↔ _
    rw [Submodule.Quotient.mk_eq_zero]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨(range f).mkQ x, rfl⟩
    · rintro ⟨z, hz⟩
      obtain ⟨x, rfl⟩ := (range f).mkQ_surjective z
      have hw : d x - w ∈ range (d.comp f) := (Submodule.Quotient.mk_eq_zero _).mp
        ((map_sub (range (d.comp f)).mkQ _ _).trans (sub_eq_zero.mpr hz))
      obtain ⟨v, hv⟩ := hw
      exact ⟨x - f v, by rw [map_sub, show d (f v) = _ from hv, sub_sub_cancel]⟩
  have he : Function.Surjective e := by
    intro z
    obtain ⟨x, rfl⟩ := (range d).mkQ_surjective z
    exact ⟨(range (d.comp f)).mkQ x, rfl⟩
  let _ := Module.Finite.of_exact hce he
  let _ := Module.Finite.of_injective a ha
  let h : (W ⧸ range d) →ₗ[K] PUnit.{1} := 0
  have heh : Function.Exact e h := fun y => iff_of_true (Subsingleton.elim _ _) (he y)
  have hh : Function.Surjective h := fun _ => ⟨0, Subsingleton.elim _ _⟩
  have hEuler := Module.sum_neg_one_pow_finrank_eq_zero_of_exact_six a b c e h ha hab hbc hce heh hh
  have hEnd : finrank K PUnit.{1} = 0 := Module.finrank_zero_of_subsingleton
  omega

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
