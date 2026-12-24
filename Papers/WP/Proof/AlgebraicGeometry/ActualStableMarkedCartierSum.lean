import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedCartierIdeal
import Mathlib.RingTheory.Flat.TorsionFree

/-! The ordered markings give the actual effective sum divisor on a
stable marked family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped BigOperators nonZeroDivisors

namespace WP.AlgebraicGeometry.MarkedCurves

variable {S : Scheme.{0}} {g n : ℕ} (F : StableMarkedCurveFamily S g n)

/-- The defining ideal of the actual sum of the ordered Cartier markings. -/
def actualStableMarkingDivisorIdeal : F.prestable.curve.IdealSheafData :=
  ∏ k : Fin n, (F.prestable.marks k).ker

private theorem affineProductIdeal {X : Scheme.{0}} (U : X.affineOpens) {J : Type}
    (s : Finset J) (I : J → X.IdealSheafData) :
    (∏ j ∈ s, I j).ideal U = ∏ j ∈ s, (I j).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j t hj h => simp [Finset.prod_insert hj, h]

/-- On every genuine affine open the divisor ideal is the product of
all actual section ideals. -/
theorem actualStableMarkingDivisorIdeal_affine (U : F.prestable.curve.affineOpens) :
    (actualStableMarkingDivisorIdeal F).ideal U = ∏ k : Fin n, (F.prestable.marks k).ker.ideal U :=
  affineProductIdeal U Finset.univ (fun k => (F.prestable.marks k).ker)

private theorem flatAffineRestriction {X : Scheme.{0}} {U V : X.affineOpens} (h : V ≤ U) :
    (X.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom.Flat := by
  have h' : V.val ≤ (𝟙 X) ⁻¹ᵁ U.val := h
  simpa [Scheme.Hom.appLE] using Scheme.Hom.flat_appLE (𝟙 X) U.property V.property h'

set_option maxHeartbeats 900000 in
-- Compare the original affine section ring actions after restriction.
private theorem restrictRegular {X : Scheme.{0}} {U V : X.affineOpens} (h : V ≤ U)
    (r : Γ(X, U.val)) (hr : r ∈ nonZeroDivisorsRight Γ(X, U.val)) :
    (X.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom r ∈
      nonZeroDivisorsRight Γ(X, V.val) := by
  let R := Γ(X, U.val)
  let T := Γ(X, V.val)
  let f : R →+* T := (X.presheaf.map (homOfLE (show V.val ≤ U.val from h)).op).hom
  let : Algebra R T := f.toAlgebra
  let : Module.Flat R T :=
    (RingHom.flat_algebraMap_iff (R := R) (S := T)).mp (flatAffineRestriction h)
  have hreg : r ∈ R⁰ := by
    have hright := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr hr
    exact isRegular_iff_mem_nonZeroDivisors.mp
      ⟨hright.left_of_commute (fun _ => Commute.all _ _), hright⟩
  have hsmul := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := T) hreg
  intro x hx
  apply hsmul
  change f r * x = f r * 0
  rw [mul_comm (f r) x, hx, mul_zero]

set_option maxHeartbeats 900000 in
-- The affine refinement must compare all original marking ideals.
/-- The global sum is Cartier on the original total curve. The product of
its local generators is regular on a common genuine affine refinement. -/
theorem actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base
    (y : F.prestable.curve) :
    ∃ (V : F.prestable.curve.affineOpens) (r : Γ(F.prestable.curve, V.val)), y ∈ V.val ∧
      (actualStableMarkingDivisorIdeal F).ideal V = Ideal.span {r} ∧
      r ∈ nonZeroDivisorsRight Γ(F.prestable.curve, V.val) := by
  classical
  let X := F.prestable.curve
  choose U r hy hr hreg using fun k => actualStableMarkedIdeal_effectiveCartier_over_any_base F k y
  let support : Set X := ⋂ k : Fin n, ((U k).val : Set X)
  have hopen : IsOpen support := isOpen_iInter_of_finite fun k => (U k).val.isOpen
  have hym : y ∈ support := Set.mem_iInter.mpr hy
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hsub⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hym hopen
  let W : X.affineOpens := ⟨V, hV⟩
  have hW (k : Fin n) : W ≤ U k := fun _ hx => Set.mem_iInter.mp (hsub hx) k
  let t (k : Fin n) : Γ(X, W.val) :=
    (X.presheaf.map (homOfLE (show W.val ≤ (U k).val from hW k)).op).hom (r k)
  have ht (k : Fin n) : (F.prestable.marks k).ker.ideal W = Ideal.span {t k} := by
    rw [← (F.prestable.marks k).ker.map_ideal (hW k), hr k, Ideal.map_span, Set.image_singleton]
    rfl
  refine ⟨W, ∏ k : Fin n, t k, hyV, ?_, ?_⟩
  · rw [actualStableMarkingDivisorIdeal_affine]
    simp_rw [ht]
    exact Ideal.prod_span_singleton _ t
  · exact Submonoid.prod_mem _ fun k _ => restrictRegular (hW k) (r k) (hreg k)

/-- The whole divisor retains its original Cartier interface over a
locally Noetherian base. -/
theorem actualStableMarkingDivisorIdeal_effectiveCartier [IsLocallyNoetherian S]
    (y : F.prestable.curve) :
    ∃ (V : F.prestable.curve.affineOpens) (r : Γ(F.prestable.curve, V.val)), y ∈ V.val ∧
      (actualStableMarkingDivisorIdeal F).ideal V = Ideal.span {r} ∧
      r ∈ nonZeroDivisorsRight Γ(F.prestable.curve, V.val) :=
  actualStableMarkingDivisorIdeal_effectiveCartier_over_any_base F y

end WP.AlgebraicGeometry.MarkedCurves
