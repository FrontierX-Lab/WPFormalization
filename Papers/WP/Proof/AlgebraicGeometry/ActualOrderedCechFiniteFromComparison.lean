import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteCohomologyFromComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechDegreeOne
import Papers.WP.Proof.AlgebraicGeometry.ActualOrderedCechPositiveMap
import Mathlib.LinearAlgebra.Quotient.Pi

/-! Finite defect on the actual degree-zero chart coefficients and
injectivity on chart intersections transfer native Čech H¹ finiteness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : TopCat.{0}} {F G : TopCat.Sheaf (ModuleCat K) X}
  (φ : F ⟶ G) {m : ℕ} (U : Fin m → Opens X)

private abbrev T (n : ℕ) := {s : Fin (n + 1) → Fin m // StrictMono s}
private abbrev W {n : ℕ} (s : T (m := m) n) := ⨅ i, U (s.val i)
private abbrev C := actualFiniteOrderedCechComplex F U
private abbrev D := actualFiniteOrderedCechComplex G U
private abbrev a (n : ℕ) := actualFiniteOrderedCechMap φ U n
private abbrev S := (C (F := F) U).sc' 0 1 2
private abbrev S' := (D (G := G) U).sc' 0 1 2

private theorem actualOrderedCech_degreeZero_range_pi : (a φ U 0).range =
    Submodule.pi Set.univ (fun (s : T (m := m) 0) ↦ (φ.hom.app (op (W U s))).hom.range) := by
  classical
  ext y
  constructor
  · rintro ⟨x, rfl⟩ s hs
    exact ⟨x s, rfl⟩
  · intro h
    choose x hx using h
    exact ⟨fun s ↦ x s (Set.mem_univ _), funext fun s ↦ hx s (Set.mem_univ _)⟩

private theorem actualOrderedCech_degreeZero_coker_finite
    [∀ s : T (m := m) 0, Module.Finite K (G.obj.obj (op (W U s)) ⧸
      (φ.hom.app (op (W U s))).hom.range)] :
    Module.Finite K ((D (G := G) U).X 0 ⧸ (a φ U 0).range) := by
  classical
  rw [actualOrderedCech_degreeZero_range_pi φ U]
  exact Module.Finite.equiv (Submodule.quotientPi _).symm

private def actualOrderedCechHomologyOne_cycleQuotient (H : TopCat.Sheaf (ModuleCat K) X) :
    (actualFiniteOrderedCechComplex H U).homology 1 ≃ₗ[K]
      LinearMap.ker ((actualFiniteOrderedCechComplex H U).sc' 0 1 2).g.hom ⧸
        ((actualFiniteOrderedCechComplex H U).sc' 0 1 2).moduleCatToCycles.range :=
  ((actualFiniteOrderedCechComplex H U).homologyIsoSc' 0 1 2
      (ComplexShape.prev_eq' _ (show (ComplexShape.up ℕ).Rel 0 1 from rfl))
      (ComplexShape.next_eq' _ (show (ComplexShape.up ℕ).Rel 1 2 from rfl))).toLinearEquiv ≪≫ₗ
    ((actualFiniteOrderedCechComplex H U).sc' 0 1 2).moduleCatHomologyIso.toLinearEquiv

set_option maxHeartbeats 600000 in
-- The ordered Čech differential into cycles is compared on its original intersections.
/-- An injective sheaf comparison on the actual chart intersections whose
chart coefficient cokernels are finite transfers finite H¹ back from the target. -/
theorem actualOrderedCechHomologyOne_finite_of_finiteChartDefect
    (hi : ∀ s : T (m := m) 1, Function.Injective (φ.hom.app (op (W U s))))
    [∀ s : T (m := m) 0, Module.Finite K (G.obj.obj (op (W U s)) ⧸
      (φ.hom.app (op (W U s))).hom.range)]
    [Module.Finite K ((D (G := G) U).homology 1)] :
    Module.Finite K ((C (F := F) U).homology 1) := by
  let b : (LinearMap.ker (S (F := F) U).g.hom) →ₗ[K] (LinearMap.ker (S' (G := G) U).g.hom) :=
    ((a φ U 1).domRestrict _).codRestrict _ (fun x ↦ by
      change (D (G := G) U).d 1 2 (a φ U 1 x.val) = 0
      rw [← actualFiniteOrderedCechMap_d φ U 1 x.val]
      have h := x.property
      change (C (F := F) U).d 1 2 x.val = 0 at h
      rw [h, map_zero])
  have hb : Function.Injective b := by
    intro x y h
    apply Subtype.ext
    funext s
    exact hi s (congrArg (fun z => z.val s) h)
  have h : b.comp (S (F := F) U).moduleCatToCycles =
      (S' (G := G) U).moduleCatToCycles.comp (a φ U 0) := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact actualFiniteOrderedCechMap_d φ U 0 x
  let : Module.Finite K ((D (G := G) U).X 0 ⧸ (a φ U 0).range) :=
    actualOrderedCech_degreeZero_coker_finite φ U
  let : Module.Finite K (LinearMap.ker (S' (G := G) U).g.hom ⧸
      (S' (G := G) U).moduleCatToCycles.range) :=
    Module.Finite.equiv (actualOrderedCechHomologyOne_cycleQuotient U G)
  let hFin := actualFiniteCohomology_of_injective_cycleComparison
    (S (F := F) U).moduleCatToCycles (S' (G := G) U).moduleCatToCycles (a φ U 0) b h hb
  let _ := hFin
  exact Module.Finite.equiv (actualOrderedCechHomologyOne_cycleQuotient U F).symm

end WP.AlgebraicGeometry.MarkedCurves
