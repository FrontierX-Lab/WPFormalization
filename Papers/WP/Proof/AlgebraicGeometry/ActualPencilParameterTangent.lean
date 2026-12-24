import Papers.WP.Proof.AlgebraicGeometry.ActualPencilBoundedTableCocycle

/-! Actual relative tangent space of the table parameter scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Polynomial Module

namespace WP.AlgebraicGeometry.MarkedCurves.PencilTangent

open PencilGrad PencilGrad.Table

variable {R K ι : Type} [CommRing R] [Field K] [Fintype ι] [DecidableEq ι]
    {w : ι → ℕ} {o : ι}

open scoped DualNumber
open PencilSlice

variable (a : Coord w o →ₐ[ℂ] ℂ)

abbrev Space := tangent (algebraMap ℂ (Coord w o)) a.toRingHom

def pointTable : Table w ℂ := a ∘ universal w o

theorem pointTable_good : Good o (pointTable a) := (universal_good w o).map a.toRingHom

def values : Space a →ₗ[ℂ] Table w ℂ where
  toFun u p := u.val (universal w o p)
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def direction (u : Space a) : Coord w o →ₐ[ℂ] ℂ[ε] where
  toFun x := (a x, u.val x)
  map_zero' := TrivSqZeroExt.ext (map_zero a) (by simpa using u.property.2.2 0)
  map_one' := TrivSqZeroExt.ext (map_one a) (by simpa using u.property.2.2 1)
  map_add' x y := TrivSqZeroExt.ext (map_add a x y) (u.property.1 x y)
  map_mul' x y := TrivSqZeroExt.ext (map_mul a x y) (u.property.2.1 x y)
  commutes' r := TrivSqZeroExt.ext (a.commutes r) (u.property.2.2 r)

theorem values_injective : Function.Injective (values a) := by
  intro u v h
  have e : direction a u = direction a v :=
    Table.unique (fun p => TrivSqZeroExt.ext rfl (congrFun h p))
  exact Subtype.ext (funext fun x => congrArg (fun t => (t x).snd) e)

theorem values_range (ho : w o = 0) (z : Table w ℂ) :
    z ∈ (values a).range ↔ Linearized o (pointTable a) z := by
  rw [← Dual.good_iff ho (pointTable_good a)]
  constructor
  · rintro ⟨u, rfl⟩
    exact (universal_good w o).map (direction a u).toRingHom
  intro hz
  let q := classify hz
  have he : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp q = a :=
    Table.unique (fun p => congrArg TrivSqZeroExt.fst (classify_apply hz p))
  have hx (x : Coord w o) : (q x).fst = a x := DFunLike.congr_fun he x
  let u : Coord w o → ℂ := fun x => (q x).snd
  have hu : u ∈ Space a := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      rw [show u (x + y) = (q (x + y)).snd from rfl, map_add]
      rfl
    · intro x y
      change (q (x * y)).snd = a x * (q y).snd + (q x).snd * a y
      rw [map_mul, ← hx, ← hx]
      rfl
    intro r
    change (q (algebraMap ℂ (Coord w o) r)).snd = 0
    rw [q.commutes]
    rfl
  exact ⟨⟨u, hu⟩, funext fun p => congrArg TrivSqZeroExt.snd (classify_apply hz p)⟩

theorem tangent_dimension {B : Type} [CommRing B] [Algebra ℂ[X] B] [Algebra ℂ B]
    [IsScalarTower ℂ ℂ[X] B] (b : Basis ι ℂ[X] B) (ho : w o = 0) (h₁ : b o = 1)
    (hb : ∀ i j k, b.repr (b i * b j) k = terms (pointTable a) i j k) :
    finrank ℂ (Space a) = finrank ℂ (bounded w b) := by
  have he : (values a).range = (readCoeffs b w).range := by
    ext z
    rw [values_range a ho, readCoeffs_range b h₁ hb]
  rw [← LinearMap.finrank_range_of_inj (values_injective a), he,
    LinearMap.finrank_range_of_inj (readCoeffs_injective _ _)]

end WP.AlgebraicGeometry.MarkedCurves.PencilTangent
