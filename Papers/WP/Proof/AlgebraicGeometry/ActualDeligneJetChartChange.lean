import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSectionChartEvaluation

/-! Comparing local monomials in two original chart coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace Coefficients

variable {X : Scheme.{0}} {M : X.Modules} {ι : Type}
    (O : ι → X.Opens) (F : Frames M O) {i j : ι} {U V W : X.Opens}

local notation "res" => openCoefficientRestriction

private theorem res_res {S T P : X.Opens} (k : S ≤ T) (l : T ≤ P) (z : Γ(X,P)) :
    res k (res l z) = res (k.trans l) z :=
  RingHom.congr_fun (openCoefficientRestriction_trans l k).symm z

def transition (hi : W ≤ O i) (hj : W ≤ O j) : Γ(X,W)ˣ :=
  Units.map (res (le_inf hi hj)).toMonoidHom (actualOpenFrameTransition O F i j)

theorem coordinate_restrict (hi : U ≤ O i) (k : W ≤ U)
    (x : actualZariskiLineSectionRing O (change O F)) :
    res k (coord O F hi x) = coord O F (k.trans hi) x :=
  res_res k _ _

theorem coordinate_change (hi : W ≤ O i) (hj : W ≤ O j) (d : ℕ)
    (x : actualZariskiLineSectionRing O (change O F))
    (hx : x ∈ actualZariskiLineSectionRing_grade O (change O F) d) :
    coord O F hi x = (transition O F hi hj : Γ(X,W)) ^ d * coord O F hj x := by
  obtain ⟨s, rfl⟩ := hx
  let k := le_inf (le_top : W ≤ ⊤) (le_inf hi hj)
  let l := inf_le_inf_left (⊤ : X.Opens) (inf_le_left : O i ⊓ O j ≤ O i)
  let r := inf_le_inf_left (⊤ : X.Opens) (inf_le_right : O i ⊓ O j ≤ O j)
  have hs : res l (s.val i) = res inf_le_right (change O F i j ^ d) * res r (s.val j) :=
    s.property i j
  have e := congrArg (res k) hs
  simp only [map_mul, res_res, map_pow] at e
  let a := DirectSum.of (actualZariskiLinePowerSections O (change O F)) d s
  change coord O F hi a = _ * coord O F hj a
  unfold a
  rw [coord_of, coord_of]
  exact e

variable {R : Type} [CommRing R] (p : X ⟶ Spec (CommRingCat.of R))

theorem jet_of_congruence (hi : U ≤ O i) (k : W ≤ U) (hj : W ≤ O j)
    (t : Γ(X,U)) (v u : Γ(X,W)) (he : res k t = v * u) (d : ℕ) (a : ℕ)
    (x : actualAffineSectionRing p O (change O F))
    (hx : x ∈ actualAffineSectionRing_grade p O (change O F) d)
    (hy : jet O F p hi t d x = Ideal.Quotient.mk _ (t ^ a)) :
    jet O F p hj v d x = Ideal.Quotient.mk _
      ((transition O F hj (k.trans hi) : Γ(X,W)) ^ d * (v * u) ^ a) := by
  change Ideal.Quotient.mk (Ideal.span {t ^ d}) (coord O F hi x) = _ at hy
  have h₁ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hy)
  have h₂ := map_dvd (res k) h₁
  rw [map_sub, map_pow, map_pow, he, mul_pow, coordinate_restrict] at h₂
  apply Ideal.Quotient.eq.mpr
  rw [Ideal.mem_span_singleton]
  change v ^ d ∣ coord O F hj x - _
  rw [coordinate_change O F hj (k.trans hi) d x hx, ← mul_sub]
  exact dvd_mul_of_dvd_right ((dvd_mul_right _ _).trans h₂) _

end Coefficients

end WP.AlgebraicGeometry.MarkedCurves.Deligne
