import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRationalEvaluation

/-! A regular equation and its local principal ideals on the original
line frames. Local quotients glue by cancellation on overlaps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (q : X ⟶ pt K) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "Grade" => actualZariskiLinePowerSections O u
local notation "A" => actualZariskiLineSectionRing O u

abbrev W (i : ι) := (⊤ : X.Opens) ⊓ O i

private abbrev rel (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)

variable {Y : Scheme.{0}} {d e : ℕ} (f : Y ⟶ X) (t : actualZariskiLinePowerSections O u e)

structure Equation (f : Y ⟶ X) (t : actualZariskiLinePowerSections O u e) : Prop where
  cancel : ∀ i (U : X.Opens) (h : U ≤ W O i),
    IsLeftRegular (openCoefficientRestriction h (t.val i))
  kernel : ∀ i z, f.app (W O i) z = 0 ↔ t.val i ∣ z


namespace Equation

theorem vanishes (h : Equation O u f t) (i : ι) :
    f.app (W O i) (t.val i) = 0 :=
  (h.kernel i _).mpr (dvd_refl _)

set_option maxHeartbeats 1000000 in
-- Cancellation uses the literal restrictions of the section in each frame.
theorem divide (h : Equation O u f t) (s : Grade (e + d))
    (hz : ∀ i, f.app (W O i) (s.val i) = 0) :
    ∃ a : Grade d, actualZariskiLinePowerSections_mul O u t a = s := by
  choose a ha using fun i => (h.kernel i _).mp (hz i)
  refine ⟨⟨a, ?_⟩, Subtype.ext (funext fun i => (ha i).symm)⟩
  intro i j
  let l : rel O i j ≤ W O i := inf_le_inf_left _ inf_le_left
  let r : rel O i j ≤ W O j := inf_le_inf_left _ inf_le_right
  let A₁ := openCoefficientRestriction l
  let A₂ := openCoefficientRestriction r
  let B := openCoefficientRestriction (inf_le_right : rel O i j ≤ O i ⊓ O j)
  have hs : A₁ (s.val i) = B (u i j ^ (e + d)) * A₂ (s.val j) := s.property i j
  have ht : A₁ (t.val i) = B (u i j ^ e) * A₂ (t.val j) := t.property i j
  change A₁ (a i) = B (u i j ^ d) * A₂ (a j)
  apply h.cancel i _ l
  change A₁ (t.val i) * A₁ (a i) = A₁ (t.val i) * (B (u i j ^ d) * A₂ (a j))
  rw [← map_mul A₁, ← ha, hs, ha, map_mul A₂, pow_add, map_mul B, ht]
  ac_rfl

end Equation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
