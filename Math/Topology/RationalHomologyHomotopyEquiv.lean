import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.LinearAlgebra.Dimension.Finrank

noncomputable section

open CategoryTheory AlgebraicTopology

namespace WP.Topology.RationalHomology

/-- The actual rational singular-homology functor, not a finite cell model. -/
abbrev functor (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)

abbrev group (X : Type) [TopologicalSpace X] (n : ℕ) : ModuleCat.{0} ℚ :=
  (functor n).obj (TopCat.of X)

/-- The actual map on rational singular homology induced by a continuous map. -/
abbrev map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (n : ℕ) : group X n ⟶ group Y n :=
  (functor n).map (TopCat.ofHom f)

@[simp] theorem map_id (X : Type) [TopologicalSpace X] (n : ℕ) :
    map (ContinuousMap.id X) n = 𝟙 (group X n) := (functor n).map_id _

@[simp] theorem map_comp {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ) :
    map (g.comp f) n = map f n ≫ map g n := (functor n).map_comp _ _

/-- Mathlib's proved singular homotopy invariance, expressed for actual continuous maps. -/
theorem map_eq_of_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (n : ℕ) : map f n = map g n := by
  obtain ⟨H⟩ := h
  exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
    (f := TopCat.ofHom f) (g := TopCat.ofHom g) H (ModuleCat.of ℚ ℚ) n

/-- A genuine homotopy equivalence induces inverse actual singular-homology maps. -/
def homotopyEquivIso {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : group X n ≅ group Y n where
  hom := map e.toFun n
  inv := map e.invFun n
  hom_inv_id := by
    rw [← map_comp, map_eq_of_homotopic e.left_inv, map_id]
  inv_hom_id := by
    rw [← map_comp, map_eq_of_homotopic e.right_inv, map_id]

@[simp] theorem homotopyEquivIso_hom {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (homotopyEquivIso e n).hom = map e.toFun n := rfl

@[simp] theorem homotopyEquivIso_inv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    (homotopyEquivIso e n).inv = map e.invFun n := rfl

/-- This equality needs no finite-dimensionality assumption or Euler characteristic. -/
theorem finrank_eq_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    Module.finrank ℚ (group X n) = Module.finrank ℚ (group Y n) :=
  (homotopyEquivIso e n).toLinearEquiv.finrank_eq

end WP.Topology.RationalHomology
