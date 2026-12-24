import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechDifferenceFromH1
import Papers.WP.Proof.AlgebraicGeometry.NativeStructureCohomologyIso

/-! Native first cohomology gives a function with a prescribed simple pole
on the actual complement of a principal closed point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}}

/-- Restrictions of literal sections of the original structure sheaf. -/
abbrev actualPoleRestrict {U V : X.Opens} (h : V ≤ U) :=
  X.presheaf.map (homOfLE h).op

theorem actualPoleRestrict_comp {U V W : X.Opens} (hWV : W ≤ V) (hVU : V ≤ U) (u : Γ(X, U)) :
    actualPoleRestrict hWV (actualPoleRestrict hVU u) =
      actualPoleRestrict (hWV.trans hVU) u := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem isUnit_actualPoleRestrict_basicOpen {U V : X.Opens} (t : Γ(X, U))
    (h : V ≤ X.basicOpen t) :
    IsUnit (actualPoleRestrict (h.trans (X.basicOpen_le t)) t) := by
  rw [← actualPoleRestrict_comp h (X.basicOpen_le t)]
  exact (X.toRingedSpace.isUnit_res_basicOpen t).map (actualPoleRestrict h).hom

/-- The actual Čech correction produces a finite-coordinate function and a
reciprocal chart whose coordinate cuts out the original point ideal. -/
theorem exists_actualSimplePoleSections (U V : X.Opens) (hCover : U ⊔ V = ⊤)
    (t : Γ(X, U)) (hBasic : X.basicOpen t = U ⊓ V)
    (hVanishing : letI := structureHasExt X; Subsingleton ((structureAb X).H 1)) :
    ∃ a : Γ(X, U), ∃ f : Γ(X, V),
      let A := X.basicOpen (1 + t * a)
      ∃ g : Γ(X, A), A ⊔ V = ⊤ ∧
        (∃ w : Γ(X, A)ˣ, g = actualPoleRestrict (X.basicOpen_le (1 + t * a)) t * (w : Γ(X, A))) ∧
        actualPoleRestrict (show A ⊓ V ≤ A from inf_le_left) g *
          actualPoleRestrict (show A ⊓ V ≤ V from inf_le_right) f = 1 := by
  let : HasExt (AdditiveSheaves X) := structureHasExt X
  let C : Bool → X.Opens := fun b => if b then V else U
  have hC : iSup C = ⊤ := by
    rw [iSup_bool_eq]
    simpa [C, sup_comm] using hCover
  let W := U ⊓ V
  let tW := actualPoleRestrict (show W ≤ U from inf_le_left) t
  have htW : IsUnit tW := isUnit_actualPoleRestrict_basicOpen t hBasic.ge
  let v := htW.unit
  obtain ⟨a, f, hDiff⟩ := exists_twoOpenCech_difference_of_nativeH1_zero
    (structureAb X) hVanishing C hC (v.inv : Γ(X, W))
  change Γ(X, U) at a
  change Γ(X, V) at f
  change actualPoleRestrict (show W ≤ V from inf_le_right) f -
    actualPoleRestrict (show W ≤ U from inf_le_left) a = (v.inv : Γ(X, W)) at hDiff
  have hEq : tW * actualPoleRestrict (show W ≤ V from inf_le_right) f =
      actualPoleRestrict (show W ≤ U from inf_le_left) (1 + t * a) := by
    have he := congrArg (tW * ·) (sub_eq_iff_eq_add.mp hDiff)
    rw [mul_add, show tW * (v.inv : Γ(X, W)) = 1 from v.val_inv] at he
    rw [map_add, map_one, map_mul]
    exact he
  let b := 1 + t * a
  let A := X.basicOpen b
  let hAU : A ≤ U := X.basicOpen_le b
  have hAv : A ⊔ V = ⊤ := by
    have hA : U ≤ A ⊔ X.basicOpen (-(t * a)) := by
      have hSub := X.basicOpen_add_le b (-(t * a))
      rw [show b + -(t * a) = 1 by simp [b], X.basicOpen_one] at hSub
      exact hSub
    have hNeg : X.basicOpen (-(t * a)) ≤ V := by
      rw [← neg_one_mul, X.basicOpen_mul, X.basicOpen_mul, hBasic]
      exact inf_le_right.trans (inf_le_left.trans inf_le_right)
    exact top_unique (hCover ▸ sup_le (hA.trans (sup_le_sup_left hNeg _)) le_sup_right)
  let w := (isUnit_actualPoleRestrict_basicOpen b (le_refl A)).unit
  let g : Γ(X, A) := actualPoleRestrict hAU t * w.inv
  refine ⟨a, f, g, hAv, ⟨w⁻¹, rfl⟩, ?_⟩
  let hZ : A ⊓ V ≤ W := inf_le_inf_right V hAU
  have hProd := congrArg (actualPoleRestrict hZ) hEq
  rw [map_mul, actualPoleRestrict_comp, actualPoleRestrict_comp, actualPoleRestrict_comp] at hProd
  change actualPoleRestrict inf_le_left (actualPoleRestrict hAU t * w.inv) *
    actualPoleRestrict inf_le_right f = 1
  let α : Γ(X, A) ⟶ Γ(X, A ⊓ V) := actualPoleRestrict inf_le_left
  rw [map_mul, actualPoleRestrict_comp, mul_right_comm, hProd]
  change actualPoleRestrict (show A ⊓ V ≤ U from inf_le_left.trans hAU) b * α w.inv = 1
  rw [← actualPoleRestrict_comp (show A ⊓ V ≤ A from inf_le_left) hAU b]
  change α w.val * α w.inv = 1
  rw [← map_mul, w.val_inv, map_one]

end WP.AlgebraicGeometry.MarkedCurves
