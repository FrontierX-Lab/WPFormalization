import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Papers.WP.Proof.AlgebraicGeometry.ActualValuedStableLineExtensions

/-! Flatness of relative normalization over an arbitrary valuation ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover

variable {R K : Type} [CommRing R] [IsDomain R] [ValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] {X Y D N : Scheme.{0}}

local notation "V" => Spec (CommRingCat.of R)
local notation "k" => Spec (CommRingCat.of K)
local notation "η" => Spec.algebraMap R K

theorem flat_subring {A B : Type} [CommRing A] [CommRing B]
    (u : R →+* A) (v : A →+* B) (hi : Function.Injective v) (hf : (v.comp u).Flat) :
    u.Flat := by
  let _ := u.toAlgebra
  let _ := (v.comp u).toAlgebra
  let _ : Module.Flat R B := hf
  change Module.Flat R A
  rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout]
  apply bot_unique
  intro x hx
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff x).mp hx
  change u a.val * x = 0 at ha
  have hb : v x ∈ Submodule.torsion R B :=
    (Submodule.mem_torsion_iff _).mpr
      ⟨a, (map_mul v _ _).symm.trans ((congrArg v ha).trans (map_zero _))⟩
  rw [Module.Flat.torsion_eq_bot, Submodule.mem_bot] at hb
  exact hi (hb.trans (map_zero v).symm)

theorem flat_of_dense (p : N ⟶ V) (i : X ⟶ N) [IsAffineHom i]
    (h : i.ker = ⊥) (hf : Flat (i ≫ p)) : Flat p := by
  let : IsSchemeTheoreticallyDominant i := ⟨h⟩
  apply HasRingHomProperty.of_iSup_eq_top (P := @Flat) (fun U => U)
    (iSup_affineOpens_eq_top N)
  intro U
  let z := (Scheme.ΓSpecIso (CommRingCat.of R)).inv
  rw [← RingHom.Flat.respectsIso.cancel_left_isIso z]
  apply flat_subring _ (i.app U).hom (i.app_injective U)
  rw [← RingHom.comp_assoc, ← CommRingCat.hom_comp, RingHom.Flat.respectsIso.cancel_left_isIso z,
    Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  exact (i ≫ p).flat_appLE (isAffineOpen_top _) (U.2.preimage i) _

/-- The relative normalization in the whole generic source is flat, including
when the source has several components and nodes. -/
theorem flat (p : D ⟶ V) (f : X ⟶ D) [IsAffineHom f] (hf : Flat (f ≫ p)) :
    Flat (f.fromNormalization ≫ p) := by
  apply flat_of_dense _ f.toNormalization f.ker_toNormalization
  rw [← Category.assoc, f.toNormalization_fromNormalization]
  exact hf

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
