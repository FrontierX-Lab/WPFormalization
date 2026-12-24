import Papers.WP.Proof.AlgebraicGeometry.ActualBranchIntegralIntersection

/-! Finite horizontal and vertical tests in a common field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


variable {V A U F L I : Type} [CommRing V] [IsDomain V] [ValuationRing V]
    [CommRing A] [Algebra V A] [Module.IsTorsionFree V A] [Algebra.FiniteType V A]
    [CommRing U] [Algebra A U] [Field F] [Algebra A F] [Algebra V F]
    [IsScalarTower V A F] [Module.IsTorsionFree V F]
    [Field L] [Algebra A L] [Algebra U L] [IsScalarTower A U L] [Finite I]

theorem horizontal_lattice (hv : ∀ a : V, a ≠ 0 → IsUnit (algebraMap A U (algebraMap V A a)))
    (f : L →ₗ[A] I → F) (hf : Function.Injective f)
    (ht : ∀ x : L, _root_.IsIntegral U x →
      (_root_.IsIntegral A x ↔ ∀ i, ∃ a : A, algebraMap A F a = f x i)) :
    Module.Finite A (integralClosure A L) := by
  let g : (I → A) →ₗ[A] I → F :=
    LinearMap.pi (fun i => (Algebra.linearMap A F).comp (LinearMap.proj i))
  let : Module.IsTorsionFree V (I → A) := torsion_free_functions V A I
  let : Module.IsTorsionFree V (I → F) := torsion_free_functions V F I
  let Q := (integralClosure U L).toSubmodule.restrictScalars A
  let M := (integralClosure A L).toSubmodule
  let : Module V L := Module.compHom L (algebraMap V A)
  let : IsScalarTower V A L := ⟨fun v a x => by
    change (v • a) • x = algebraMap V A v • a • x
    rw [Algebra.smul_def v, mul_smul]⟩
  have hd (a : V) (ha : a ≠ 0) : Function.Surjective (fun y : Q => a • y) := by
    obtain ⟨c, hc⟩ := isUnit_iff_exists_inv.mp (hv a ha)
    rintro ⟨x, hx⟩
    refine ⟨⟨c • x, (integralClosure U L).toSubmodule.smul_mem c hx⟩, Subtype.ext ?_⟩
    change algebraMap V A a • c • x = x
    rw [← IsScalarTower.algebraMap_smul U, smul_smul, hc, one_smul]
  have hfg : (M.comap Q.subtype).FG := by
    apply lattice_intersection V g (f.domRestrict Q) (hf.comp Subtype.val_injective) hd
    intro x
    change _root_.IsIntegral A x.val ↔ f x.val ∈ LinearMap.range g
    rw [ht x.val x.property]
    constructor
    · intro h
      choose a ha using h
      exact ⟨a, funext ha⟩
    · rintro ⟨a, ha⟩ i
      exact ⟨a i, congrFun ha i⟩
  have he : (M.comap Q.subtype).map Q.subtype = M := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    apply inf_eq_right.mpr
    intro x hx
    exact IsIntegral.tower_top (A := U) (x := x) (R := A) hx
  have h := hfg.map Q.subtype
  rw [he] at h
  exact Module.Finite.iff_fg.mpr h

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
