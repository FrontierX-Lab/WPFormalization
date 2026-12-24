import Papers.WP.Proof.AlgebraicGeometry.ActualIntegralCoverSections

/-! Clear valuation denominators in an algebra integral over the generic target. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

open scoped nonZeroDivisors

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]
    {A T C E B : CommRingCat.{0}}
local notation "η" => CommRingCat.ofHom (algebraMap R K)

theorem generic_localization (e : CommRingCat.of R ⟶ A) (u : A ⟶ T)
    (t : CommRingCat.of K ⟶ T) (hp : IsPushout e (η) u t) :
    letI := u.hom.toAlgebra
    IsLocalization (R⁰.map e.hom) T := by
  let _ := e.hom.toAlgebra
  let _ := u.hom.toAlgebra
  let _ := t.hom.toAlgebra
  let _ := (u.hom.comp e.hom).toAlgebra
  have : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R K T := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hp.w)
  exact (Algebra.isLocalization_iff_isPushout R⁰ K).mpr
    (CommRingCat.isPushout_iff_isPushout.mp hp)

theorem localization_iso (M : Submonoid C) (j : C ⟶ E) (ψ : E ⟶ B) (i : C ⟶ B)
    (h : j ≫ ψ = i) (hi : Function.Injective i)
    (hl : letI := j.hom.toAlgebra; IsLocalization M E)
    (hc : ∀ x : B, ∃ m : M, ∃ c : C, x * i m.val = i c) : IsIso ψ := by
  let _ := j.hom.toAlgebra
  let _ : IsLocalization M E := hl
  have he (c : C) : ψ (algebraMap C E c) = i c := ConcreteCategory.congr_hom h c
  apply (ConcreteCategory.isIso_iff_bijective ψ).mpr
  constructor
  · apply (injective_iff_map_eq_zero ψ.hom).mpr
    intro x hx
    obtain ⟨⟨a, m⟩, ha⟩ := IsLocalization.surj M x
    have he' : i a = 0 := by
      rw [← he, ← ha, map_mul, hx, zero_mul]
    have hz := hi (he'.trans (map_zero i.hom).symm)
    apply (IsLocalization.map_units E m).mul_right_cancel
    exact ha.trans (by rw [hz, map_zero, zero_mul])
  intro x
  obtain ⟨m, c, hm⟩ := hc x
  refine ⟨IsLocalization.mk' E c m, ?_⟩
  apply ((IsLocalization.map_units E m).map ψ.hom).mul_right_cancel
  change ψ.hom _ * ψ.hom _ = x * ψ.hom _
  rw [← map_mul, IsLocalization.mk'_spec]
  exact (he c).trans (hm.symm.trans (by rw [← he m.val]))

theorem comparison_iso (e : CommRingCat.of R ⟶ A) (u : A ⟶ T)
    (t : CommRingCat.of K ⟶ T) (hp : IsPushout e (η) u t)
    (c : CommRingCat.of R ⟶ C) (j : C ⟶ E)
    (s : CommRingCat.of K ⟶ E) (hq : IsPushout c (η) j s)
    (v : A ⟶ C) (a : A ⟶ B) (w : T ⟶ B) (i : C ⟶ B) (ψ : E ⟶ B)
    (he : e ≫ v = c) (ha : v ≫ i = a) (hb : u ≫ w = a) (hj : j ≫ ψ = i)
    (hw : w.hom.IsIntegral) (hi : Function.Injective i)
    (hc : letI := a.hom.toAlgebra
          ∀ x : B, _root_.IsIntegral A x → ∃ z : C, i z = x) : IsIso ψ := by
  apply localization_iso _ j ψ i hj hi (generic_localization c j s hq)
  intro x
  let _ := a.hom.toAlgebra
  let _ := u.hom.toAlgebra
  let _ := w.hom.toAlgebra
  let _ : IsLocalization (R⁰.map e.hom) T := generic_localization e u t hp
  have : IsScalarTower A T B := IsScalarTower.of_algebraMap_eq'
    (congrArg CommRingCat.Hom.hom hb.symm)
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (R⁰.map e.hom)
    x (show _root_.IsIntegral T x from hw x)
  obtain ⟨z, hz⟩ := hc _ hm
  rcases m with ⟨m, r, hr, rfl⟩
  refine ⟨⟨c r, r, hr, rfl⟩, z, ?_⟩
  have h₀ : i (c r) = a (e r) :=
    ConcreteCategory.congr_hom (show c ≫ i = e ≫ a by rw [← he, Category.assoc, ha]) r
  rw [hz, Submonoid.smul_def, Algebra.smul_def, mul_comm x]
  exact congrArg (· * x) h₀

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
