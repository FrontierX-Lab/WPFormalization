import Papers.WP.Proof.AlgebraicGeometry.ActualStablePencilSocleLift

/-! Positive twists on the affine pencil. The difference equation in degree one
implies the difference equations in every positive degree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves.PencilLift

variable {Z : Scheme.{0}} {U V : Z.Opens}

/-- Coordinates of a degree-n section agree after multiplying by the n-th power
of the transition function g. -/
def Matches (g : Γ(Z, U)) (n : ℕ) (x : Γ(Z, U)) (y : Γ(Z, V)) : Prop :=
  left U V x = left U V g ^ n * right U V y

/-- Vanishing of the overlap obstruction for the n-th twist. -/
def Difference (g : Γ(Z, U)) (V : Z.Opens) (n : ℕ) : Prop :=
  ∀ z : Γ(Z, U ⊓ V), ∃ (a : Γ(Z, U)) (b : Γ(Z, V)),
    left U V g ^ n * right U V b - left U V a = z

variable {g : Γ(Z, U)} {f : Γ(Z, V)}

theorem Difference.positive (h : Difference g V 1) (hr : left U V g * right U V f = 1)
    (n : ℕ) (hn : 0 < n) : Difference g V n := by
  intro z
  obtain ⟨a, b, he⟩ := h z
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine ⟨a, f ^ m * b, ?_⟩
  rw [map_mul, map_pow, pow_succ', mul_assoc, ← mul_assoc (_ ^ m), ← mul_pow, hr,
    one_pow, one_mul, ← he, pow_one]

theorem Difference.tangent (h : Difference g V 2) (hr : left U V g * right U V f = 1) :
    Solvable g f := by
  intro z
  obtain ⟨a, b, he⟩ := h (left U V g * z)
  refine ⟨-a, b, ?_⟩
  have hh := congrArg (fun y => right U V f * y) he
  change right U V f * (_ - _) = right U V f * (left U V g * z) at hh
  rw [← mul_assoc _ _ z, mul_comm (right U V f) (left U V g), hr, one_mul, mul_sub,
    ← mul_assoc, pow_two, ← mul_assoc, mul_comm (right U V f) (left U V g), hr, one_mul] at hh
  rw [map_neg, neg_mul, add_comm, ← sub_eq_add_neg, mul_comm (left U V a)]
  exact hh

variable {ι : Type} (O : ι → Z.Opens) (u : ∀ i j, Γ(Z, O i ⊓ O j))

local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "P" => power O u
local notation "R" => actualPositivePowerPencilCoordinate O u

set_option maxHeartbeats 1200000 in
-- Express both restrictions and the common section on the intersection in the first frame.
/-- In the frames given by the two chosen sections, the Čech differential is
the difference with transition function t/s. -/
theorem difference_of_H1 [HasExt.{0} (AdditiveSheaves Z)]
    (hO : iSup O = ⊤) (hu : ∀ i j, IsUnit (u i j))
    {n : ℕ} (s t : L n) (hc : D s ⊔ D t = ⊤)
    (hH : Subsingleton (((SheafOfModules.toSheaf Z.ringCatSheaf).obj (P n)).H 1)) :
    Difference (R s t) (D t) 1 := by
  intro z
  let A := D s
  let B := D t
  let T := A ⊓ B
  let W : Bool → Z.Opens | false => A | true => B
  have hW : iSup W = ⊤ := by simpa only [iSup_bool_eq, W, A, B, sup_comm] using hc
  let F := (SheafOfModules.toSheaf Z.ringCatSheaf).obj (P n)
  obtain ⟨x, y, he⟩ := exists_twoOpenCech_difference_of_nativeH1_zero F hH W hW
    (z • onOpen O u s T)
  have hs : ∀ i, IsUnit ((onOpen O u s A).val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu s le_rfl
  have ht : ∀ i, IsUnit ((onOpen O u t B).val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu t le_rfl
  obtain ⟨a, ha⟩ := (frame_bijective O _ hO (onOpen O u s A) hs).2 x
  obtain ⟨b, hb⟩ := (frame_bijective O _ hO (onOpen O u t B) ht).2 y
  have hT : ∀ i, IsUnit ((onOpen O u s T).val i) :=
    actualZariskiLineOpenPowerSection_coefficients_are_units_on_nonvanishing O u hu s inf_le_left
  refine ⟨a, b, (frame_bijective O _ hO (onOpen O u s T) hT).1 ?_⟩
  have hst := congrArg (openModuleRestriction (P n) (inf_le_left : T ≤ A))
    (ratio_eq O u hu s t)
  rw [onOpen_restrict, map_smulₛₗ, onOpen_restrict] at hst
  change openModuleRestriction (P n) (inf_le_right : T ≤ B) y -
    openModuleRestriction (P n) (inf_le_left : T ≤ A) x = z • onOpen O u s T at he
  change a • onOpen O u s A = x at ha
  change b • onOpen O u t B = y at hb
  rw [← ha, ← hb, map_smulₛₗ, map_smulₛₗ, onOpen_restrict, onOpen_restrict, hst,
    smul_smul, ← sub_smul, mul_comm] at he
  rw [pow_one]
  exact he

end WP.AlgebraicGeometry.MarkedCurves.PencilLift
