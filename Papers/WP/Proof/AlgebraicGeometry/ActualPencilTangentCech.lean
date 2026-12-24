import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSectionTrivialization
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSocleCoordinates
import Papers.WP.Proof.AlgebraicGeometry.ActualTwoOpenCechDifferenceFromH1

/-! Vanishing of the first cohomology of the square of the line solves
the linearized reciprocal equation on the actual pencil overlap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {X : Scheme.{0}} {ι : Type} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "P" => power O u
local notation "R" => actualPositivePowerPencilCoordinate O u

private abbrev product {n : ℕ} {V : X.Opens} (x y : Γ(P n, V)) :=
  actualZariskiLineOpenPowerSection_mul O u x y

private theorem unit_product {n : ℕ} {V : X.Opens} (x y : Γ(P n, V))
    (hx : ∀ i, IsUnit (x.val i)) (hy : ∀ i, IsUnit (y.val i)) (i : ι) :
    IsUnit ((product O u x y).val i) := (hx i).mul (hy i)

private theorem restrict_square {n : ℕ} (x : L n) {V W : X.Opens} (h : W ≤ V)
    (a : Γ(X, V)) :
    openModuleRestriction (P (n + n)) h
      (a • product O u (onOpen O u x V) (onOpen O u x V)) =
      openCoefficientRestriction h a • product O u (onOpen O u x W) (onOpen O u x W) := by
  rw [map_smulₛₗ, actualZariskiLineOpenPowerSection_mul_restrict,
    onOpen_restrict]

private theorem square_ratio {n : ℕ} (hu : ∀ i j, IsUnit (u i j)) (s t : L n)
    {W : X.Opens} (h : W ≤ D s) :
    product O u (onOpen O u t W) (onOpen O u t W) = openCoefficientRestriction h (R s t) •
      product O u (onOpen O u s W) (onOpen O u t W) := by
  have he := congrArg (openModuleRestriction (P n) h) (ratio_eq O u hu s t)
  rw [onOpen_restrict, map_smulₛₗ, onOpen_restrict] at he
  have hm (a : Γ(X, W)) (x y : Γ(P n, W)) :
      product O u (a • x) y = a • product O u x y := by
    apply Subtype.ext
    funext i
    exact mul_assoc _ _ _
  rw [← hm, ← he]

private theorem product_comm {n : ℕ} {W : X.Opens} (x y : Γ(P n, W)) :
    product O u x y = product O u y x :=
  Subtype.ext (funext fun _ => mul_comm _ _)

private theorem coefficient (hO : iSup O = ⊤) (hu : ∀ i j, IsUnit (u i j))
    {n : ℕ} (s : L n) (a : Γ(P (n + n), D s)) :
    ∃ b : Γ(X, D s), b • product O u (onOpen O u s (D s)) (onOpen O u s (D s)) = a := by
  have hs : ∀ i, IsUnit ((onOpen O u s (D s)).val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu s le_rfl
  exact (frame_bijective O _ hO _ (unit_product O u _ _ hs hs)).2 a

set_option maxRecDepth 4200 in
set_option maxHeartbeats 2150000 in
-- Rewrite both Čech restrictions in the common frame given by the product of the sections.
/-- The Čech difference for L², divided by st, is the linear correction equation. -/
theorem solvable_of_H1 [HasExt.{0} (AdditiveSheaves X)]
    (hO : iSup O = ⊤) (hu : ∀ i j, IsUnit (u i j))
    {n : ℕ} (s t : L n) (hc : D s ⊔ D t = ⊤)
    (hH : Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj (P (n + n))).H 1)) :
    Solvable (R s t) (R t s) := by
  intro z
  let V := D s
  let W := D t
  let T := V ⊓ W
  let U : Bool → X.Opens | false => V | true => W
  have hU : iSup U = ⊤ := by simpa only [iSup_bool_eq, U, V, W, sup_comm] using hc
  let M := product O u (onOpen O u s T) (onOpen O u t T)
  let F := (SheafOfModules.toSheaf X.ringCatSheaf).obj (P (n + n))
  obtain ⟨x, y, he⟩ := exists_twoOpenCech_difference_of_nativeH1_zero F hH U hU (z • M)
  let a : Γ(P (n + n), V) := x
  let b : Γ(P (n + n), W) := y
  change openModuleRestriction (P (n + n)) (inf_le_right : T ≤ W) b -
    openModuleRestriction (P (n + n)) (inf_le_left : T ≤ V) a = z • M at he
  obtain ⟨α, hα⟩ := coefficient O u hO hu s a
  obtain ⟨β, hβ⟩ := coefficient O u hO hu t b
  rw [← hα, ← hβ, restrict_square, restrict_square,
    square_ratio O u hu s t (inf_le_left : T ≤ V),
    square_ratio O u hu t s (inf_le_right : T ≤ W),
    product_comm O u (onOpen O u t T), smul_smul, smul_smul, ← sub_smul] at he
  have hs : ∀ i, IsUnit ((onOpen O u s T).val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu s inf_le_left
  have ht : ∀ i, IsUnit ((onOpen O u t T).val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu t inf_le_right
  have h := (frame_bijective O _ hO M (unit_product O u _ _ hs ht)).1 he
  refine ⟨-α, β, ?_⟩
  rw [map_neg, neg_mul, add_comm, mul_comm (left _ _ (R s t)), ← sub_eq_add_neg]
  exact h

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
