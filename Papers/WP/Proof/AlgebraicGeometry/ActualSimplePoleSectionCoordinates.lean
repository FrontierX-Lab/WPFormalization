import Papers.WP.Proof.AlgebraicGeometry.ActualSimplePoleRankBound

/-! Explicit power sections on the line associated to the simple pole divisor. -/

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

/-- The two opens before passing to the pencil. -/
abbrev opens : Bool → X.Opens | false => C.U | true => C.V

theorem opens_cover : iSup C.opens = ⊤ := by
  rw [iSup_bool_eq]
  exact (sup_comm C.V C.U).trans C.cover

/-- Glue the two trivializations by the given power of the common parameter. -/
def transition (d : ℕ) : ∀ i j, Γ(X, C.opens i ⊓ C.opens j)
  | false, false => 1
  | false, true => (left C.U C.V C.t) ^ d
  | true, false =>
    (actualPoleRestrict (inf_comm C.V C.U).le (↑(C.unit.unit⁻¹) : Γ(X, C.U ⊓ C.V))) ^ d
  | true, true => 1

theorem units (d : ℕ) (i j : Bool) : IsUnit (C.transition d i j) := by
  cases i <;> cases j
  · exact isUnit_one
  · exact C.unit.pow d
  · exact ((C.unit.unit⁻¹).isUnit.map (actualPoleRestrict (inf_comm C.V C.U).le).hom).pow d
  · exact isUnit_one

theorem res_self {W : X.Opens} (x : Γ(X, W)) : actualPoleRestrict le_rfl x = x := by
  change X.presheaf.map ((𝟙 W).op) x = x
  simp

private abbrev into (W : X.Opens) : W ≤ ⊤ ⊓ W := le_inf le_top le_rfl

local notation "L" => actualZariskiLinePowerSections C.opens

variable {d k : ℕ}

/-- The literal coefficient in the corresponding trivialization. -/
def read (z : L (C.transition d) k) (i : Bool) : Γ(X, C.opens i) :=
  actualPoleRestrict (into _) (z.val i)

theorem read_ext {x y : L (C.transition d) k}
    (h₁ : C.read x false = C.read y false) (h₂ : C.read x true = C.read y true) :
    x = y := by
  apply Subtype.ext
  funext i
  have h : C.read x i = C.read y i := by cases i <;> assumption
  have hh := congrArg (actualPoleRestrict (show ⊤ ⊓ C.opens i ≤ C.opens i from inf_le_right)) h
  rw [read, read, actualPoleRestrict_comp, actualPoleRestrict_comp, res_self, res_self] at hh
  exact hh

theorem read_match (z : L (C.transition d) k) :
    Matches C.t (d * k) (C.read z false) (C.read z true) := by
  have h := z.property false true
  let W := C.U ⊓ C.V
  change actualPoleRestrict (show ⊤ ⊓ W ≤ ⊤ ⊓ C.U from inf_le_inf_left _ inf_le_left)
      (z.val false) = actualPoleRestrict (show ⊤ ⊓ W ≤ W from inf_le_right)
        ((left C.U C.V C.t ^ d) ^ k) *
      actualPoleRestrict (show ⊤ ⊓ W ≤ ⊤ ⊓ C.V from inf_le_inf_left _ inf_le_right)
        (z.val true) at h
  have hh := congrArg (actualPoleRestrict (into W)) h
  rw [actualPoleRestrict_comp, map_mul, actualPoleRestrict_comp, res_self,
    actualPoleRestrict_comp, ← pow_mul] at hh
  change actualPoleRestrict (show W ≤ C.U from inf_le_left) (C.read z false) =
    _ * actualPoleRestrict (show W ≤ C.V from inf_le_right) (C.read z true)
  rw [read, read, actualPoleRestrict_comp, actualPoleRestrict_comp]
  exact hh

private theorem match_reverse {a : Γ(X, C.U)} {b : Γ(X, C.V)}
    (h : Matches C.t (d * k) a b) :
    left C.V C.U b = C.transition d true false ^ k * right C.V C.U a := by
  let u := C.unit.unit
  have he : right C.U C.V b = (↑(u⁻¹) : Γ(X, C.U ⊓ C.V)) ^ (d * k) * left C.U C.V a := by
    rw [show left C.U C.V a = _ from h, ← mul_assoc]
    change _ = ((↑(u⁻¹) : Γ(X, C.U ⊓ C.V)) ^ (d * k) * (u : Γ(X, C.U ⊓ C.V)) ^ (d * k)) * _
    rw [← mul_pow, Units.inv_mul, one_pow, one_mul]
  have hh := congrArg (actualPoleRestrict (inf_comm C.V C.U).le) he
  change actualPoleRestrict _ (actualPoleRestrict inf_le_right b) =
    actualPoleRestrict _ (_ * actualPoleRestrict inf_le_left a) at hh
  rw [actualPoleRestrict_comp, map_mul, map_pow, pow_mul, actualPoleRestrict_comp] at hh
  exact hh

set_option maxHeartbeats 700000 in
-- All four overlaps here are restrictions inside the original scheme.
/-- Turn a matching pair into an actual global section. -/
def sectionOf (a : Γ(X, C.U)) (b : Γ(X, C.V)) (h : Matches C.t (d * k) a b) :
    L (C.transition d) k := by
  let c : ∀ i, Γ(X, C.opens i) | false => a | true => b
  have hc (i j : Bool) :
      left (C.opens i) (C.opens j) (c i) =
        C.transition d i j ^ k * right (C.opens i) (C.opens j) (c j) := by
    cases i <;> cases j
    · rw [transition, one_pow, one_mul]
    · rw [transition, ← pow_mul]
      exact h
    · exact C.match_reverse h
    · rw [transition, one_pow, one_mul]
  refine ⟨fun i => actualPoleRestrict inf_le_right (c i), ?_⟩
  intro i j
  let W := C.opens i ⊓ C.opens j
  let hW : ⊤ ⊓ W ≤ W := inf_le_right
  have hh := congrArg (actualPoleRestrict hW) (hc i j)
  change actualPoleRestrict hW (actualPoleRestrict inf_le_left (c i)) =
    actualPoleRestrict hW (_ * actualPoleRestrict inf_le_right (c j)) at hh
  rw [actualPoleRestrict_comp, map_mul, actualPoleRestrict_comp] at hh
  change actualPoleRestrict (inf_le_inf_left ⊤ inf_le_left)
      (actualPoleRestrict inf_le_right (c i)) =
    actualPoleRestrict hW (C.transition d i j ^ k) *
      actualPoleRestrict (inf_le_inf_left ⊤ inf_le_right)
        (actualPoleRestrict inf_le_right (c j))
  rw [actualPoleRestrict_comp, actualPoleRestrict_comp]
  exact hh

theorem read_sectionOf (a : Γ(X, C.U)) (b : Γ(X, C.V)) (h : Matches C.t (d * k) a b) :
    C.read (C.sectionOf a b h) false = a ∧ C.read (C.sectionOf a b h) true = b := by
  have he {W : X.Opens} (v : Γ(X, W)) :
      actualPoleRestrict (into W) (actualPoleRestrict inf_le_right v) = v := by
    rw [actualPoleRestrict_comp, res_self]
  exact ⟨he a, he b⟩

theorem basic_sectionOf (a : Γ(X, C.U)) (b : Γ(X, C.V)) (h : Matches C.t (d * k) a b) :
    actualZariskiLinePowerSections_nonvanishing C.opens (C.transition d) (C.sectionOf a b h) =
      X.basicOpen a ⊔ X.basicOpen b := by
  have he {W : X.Opens} (v : Γ(X, W)) :
      X.basicOpen (actualPoleRestrict (show ⊤ ⊓ W ≤ W from inf_le_right) v) =
        X.basicOpen v := by
    rw [Scheme.basicOpen_res, top_inf_eq, inf_eq_right.mpr (X.basicOpen_le v)]
  rw [actualZariskiLinePowerSections_nonvanishing, iSup_bool_eq, sup_comm]
  exact congrArg₂ (· ⊔ ·) (he a) (he b)

end SimpleChart

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
