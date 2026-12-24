import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleSectionCoordinates

/-! The pole filtration bounds the original graded section ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

open PencilLift

namespace SimpleChart

variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
    (C : SimpleChart q)

local notation "S" => actualAffinePowerSections q C.opens

private theorem read_smul {d k : ℕ} (r : K) (z : S (C.transition d) k) (i : Bool) :
    C.read (d := d) (k := k) (r • z) i =
      affineGroundConstants q (C.opens i) r * C.read (d := d) (k := k) z i := by
  let W := C.opens i
  let h : W ≤ ⊤ ⊓ W := le_inf le_top le_rfl
  let M := actualZariskiGluedLine C.opens (fun i j => C.transition d i j ^ k)
  have htop : affineGroundConstants q ⊤ = affineGroundConstantsTop q :=
    congrArg ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ ·) q.appLE_eq_app
  have hh : (r • z : S (C.transition d) k) = (affineGroundConstantsTop q r) •
      (show actualZariskiLinePowerSections C.opens (C.transition d) k from z) := by
    rw [← htop]
    exact affineGroundModuleSheafFunctor_smul q M ⊤ r z
  rw [hh]
  change actualPoleRestrict h (actualPoleRestrict (show ⊤ ⊓ W ≤ ⊤ from inf_le_left)
    (affineGroundConstantsTop q r) * z.val i) = _
  rw [map_mul, actualPoleRestrict_comp]
  have he : actualPoleRestrict (show W ≤ ⊤ from le_top) (affineGroundConstantsTop q r) =
      affineGroundConstants q W r := by
    change (affineGroundConstantsTop q ≫ actualPoleRestrict _) r = _
    rw [affineGroundConstantsTop, Category.assoc]
    rfl
  rw [he]
  rfl

/-- Read both coefficients without changing the original ground module structure. -/
def readLinear (d k : ℕ) : S (C.transition d) k →ₗ[K] C.pairs (d * k) where
  toFun z := ⟨(C.read (d := d) (k := k) z false, C.read (d := d) (k := k) z true),
    C.read_match (d := d) (k := k) z⟩
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext
    · exact map_add (actualPoleRestrict
        (show C.opens false ≤ ⊤ ⊓ C.opens false from le_inf le_top le_rfl)).hom
        (x.val false) (y.val false)
    · exact map_add (actualPoleRestrict
        (show C.opens true ≤ ⊤ ⊓ C.opens true from le_inf le_top le_rfl)).hom
        (x.val true) (y.val true)
  map_smul' r z := Subtype.ext (Prod.ext (C.read_smul r z false) (C.read_smul r z true))

theorem readLinear_injective (d k : ℕ) : Function.Injective (C.readLinear d k) := by
  intro x y h
  exact C.read_ext (d := d) (k := k)
    (congrArg (fun p => p.val.1) h) (congrArg (fun p => p.val.2) h)

/-- A uniform rank estimate in every power of the actual pole line. -/
theorem rank_sections [Finite (IrreducibleComponent X)]
    (hc : Function.Surjective (affineGroundConstantsTop q)) (d k : ℕ) :
    Module.Finite K (S (C.transition d) k) ∧
      Module.finrank K (actualAffineSectionRing_grade q C.opens (C.transition d) k) ≤
        1 + d * k * Nat.card (IrreducibleComponent X) := by
  obtain ⟨hf,hr⟩ := C.rank_pairs hc (d * k)
  let h := C.readLinear_injective d k
  let hfinite := Module.Finite.of_injective (C.readLinear d k) h
  refine ⟨hfinite, ?_⟩
  rw [actualAffineSectionRing_grade_eq_range]
  exact (LinearMap.finrank_range_le _).trans
    ((LinearMap.finrank_le_finrank_of_injective h).trans hr)

end SimpleChart

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
