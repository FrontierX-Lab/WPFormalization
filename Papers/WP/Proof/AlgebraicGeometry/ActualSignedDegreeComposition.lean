import Papers.WP.Proof.AlgebraicGeometry.ActualSignedDegreeDefect

/-! Additivity of finite defects and the defect of a principal parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.SignedDegree

open Module LinearMap

variable {K X Y Z : Type} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]

namespace Defect

theorem bijective {f : X →ₗ[K] Y} (hf : Function.Bijective f) : Defect f 0 := by
  have h : Subsingleton (Y ⧸ range f) := by
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := (range f).mkQ_surjective x
    obtain ⟨b, rfl⟩ := (range f).mkQ_surjective y
    exact ((Submodule.Quotient.mk_eq_zero _).mpr (hf.2 a)).trans
      ((Submodule.Quotient.mk_eq_zero _).mpr (hf.2 b)).symm
  exact ⟨hf.1, inferInstance, Module.finrank_zero_of_subsingleton⟩

theorem surjective {f : X →ₗ[K] Y} (hf : Defect f 0) : Function.Surjective f := by
  let _ := hf.finite
  have h := finrank_zero_iff.mp hf.rank
  exact fun y => (Submodule.Quotient.mk_eq_zero (range f)).mp (Subsingleton.elim _ _)

/-- The defect of a composite of injective maps is the sum of the two defects. -/
theorem comp {f : X →ₗ[K] Y} {g : Y →ₗ[K] Z} {a b : ℕ} (hg : Defect g b)
    (hf : Defect f a) : Defect (g.comp f) (a + b) := by
  by_cases h : a + b = 0
  · obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp h
    exact bijective ⟨hg.inj.comp hf.inj, hg.surjective.comp hf.surjective⟩
  let _ := hf.finite
  let _ := hg.finite
  have hi : Function.Injective (g.comp f) := hg.inj.comp hf.inj
  have h₁ : Subsingleton (ker g) := by
    rw [ker_eq_bot.mpr hg.inj]
    infer_instance
  have h₂ : Subsingleton (ker (g.comp f)) := by
    rw [ker_eq_bot.mpr hi]
    infer_instance
  have he := change_domain g f hf.inj
  rw [hf.rank, hg.rank, Module.finrank_zero_of_subsingleton (M := ker g),
    Module.finrank_zero_of_subsingleton (M := ker (g.comp f))] at he
  have hs : finrank K (Z ⧸ range (g.comp f)) = a + b := by omega
  exact ⟨hi, Module.finite_of_finrank_pos (by omega), hs⟩

/-- An evaluation whose kernel is the given range contributes exactly one. -/
theorem evaluation {f : X →ₗ[K] Y} (hf : Function.Injective f) (p : Y →ₗ[K] K)
    (hp : Function.Surjective p) (h : range f = ker p) : Defect f 1 := by
  let e := (Submodule.quotEquivOfEq _ _ h).trans (p.quotKerEquivOfSurjective hp)
  exact ⟨hf, Module.Finite.of_injective e.toLinearMap e.injective,
    e.finrank_eq.trans (Module.finrank_self K)⟩

end Defect

end WP.AlgebraicGeometry.MarkedCurves.SignedDegree
