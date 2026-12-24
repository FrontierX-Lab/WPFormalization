import Papers.WP.Proof.AlgebraicGeometry.ActualPencilNodeData
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilChartPowerBasis

/-! The original affine first jets read in the graded section ring. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualAffineSectionRing p O u
local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
local notation "W" => actualZariskiLinePowerSections_chartOpen O u
local notation "R" => actualPositivePowerPencilCoordinate O u

def evalAt (x : X) (i : ι) (hi : x ∈ O i) : A →+* X.presheaf.stalk x :=
  (X.presheaf.germ (⊤ ⊓ O i) x ⟨trivial,hi⟩).hom.comp (actualZariskiLineSectionRing_chart O u i)

variable (x : X) (i : ι) (hi : x ∈ O i)

theorem evalAt_section {n : ℕ} (s : L n) :
    evalAt p O u x i hi (e n s) = X.presheaf.germ (⊤ ⊓ O i) x ⟨trivial,hi⟩ (s.val i) := by
  change X.presheaf.germ (⊤ ⊓ O i) x ⟨trivial,hi⟩
    (actualZariskiLineSectionRing_chart O u i (DirectSum.of L n s)) = _
  rw [actualZariskiLineSectionRing_chart_of]

include hi in
theorem window_mem (hu : ∀ a b, IsUnit (u a b)) {n : ℕ} {s : L n}
    (h : x ∈ D s) : x ∈ W s i := by
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp h
  have h' : x ∈ ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) ⊓ W s j :=
    ⟨⟨trivial, hi, ((X.basicOpen_le (s.val j)) hj).2⟩, hj⟩
  rw [← actualZariskiLinePowerSections_chartOpen_overlap O u s i j (hu i j)] at h'
  exact h'.2

theorem evalAt_unit_iff (hu : ∀ a b, IsUnit (u a b)) {n : ℕ} (s : L n) :
    IsUnit (evalAt p O u x i hi (e n s)) ↔ x ∈ D s := by
  rw [evalAt_section, ← X.toRingedSpace.mem_basicOpen]
  exact ⟨fun h => Opens.mem_iSup.mpr ⟨i, h⟩, window_mem O u x i hi hu⟩

theorem evalAt_read (hu : ∀ a b, IsUnit (u a b)) (t : L 1)
    (hx : x ∈ D t) (n : ℕ) (a : G n) :
    X.presheaf.germ (D t) x hx (read p O u t n a) * evalAt p O u x i hi (e 1 t) ^ n =
      evalAt p O u x i hi a.val := by
  have h := window_mem O u x i hi hu hx
  let φ := (X.presheaf.germ (W t i) x h).hom
  have he (z : A) : φ (chart p O u t i z) = evalAt p O u x i hi z :=
    ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE (frameOpen O u t i)) x h)
      (actualZariskiLineSectionRing_chart O u i z)
  have H := congrArg φ (fraction_eval p O u t n a i)
  rw [map_mul, map_pow, he, he] at H
  have hr (b : Γ(X,D t)) : φ (restrict (onWindow O u t i) b) = X.presheaf.germ (D t) x hx b :=
    ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE (onWindow O u t i)) x h) b
  rw [hr] at H
  exact H

theorem evalAt_ratio (hu : ∀ a b, IsUnit (u a b)) (t s : L 1) (hx : x ∈ D t) :
    X.presheaf.germ (D t) x hx (R t s) * evalAt p O u x i hi (e 1 t) =
      evalAt p O u x i hi (e 1 s) := by
  have H := evalAt_read p O u x i hi hu t hx 1 ⟨e 1 s, s, rfl⟩
  rw [pow_one] at H
  exact H

theorem evalAt_scalar (hu : ∀ a b, IsUnit (u a b)) (t : L 1) (hx : x ∈ D t) (c : K) :
    evalAt p O u x i hi (algebraMap K A c) =
      X.presheaf.germ (D t) x hx (affineGroundConstants p (D t) c) := by
  have h := window_mem O u x i hi hu hx
  let φ := (X.presheaf.germ (W t i) x h).hom
  have he (z : A) : φ (chart p O u t i z) = evalAt p O u x i hi z :=
    ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE (frameOpen O u t i)) x h)
      (actualZariskiLineSectionRing_chart O u i z)
  rw [← he, chart_scalar]
  exact ConcreteCategory.congr_hom (X.presheaf.germ_res (homOfLE (onWindow O u t i)) x h) _

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
