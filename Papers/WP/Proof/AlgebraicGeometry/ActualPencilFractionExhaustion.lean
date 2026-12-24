import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFractions

/-! On a pencil chart each function is an actual homogeneous fraction.
A homogeneous basis makes every fixed-degree readout injective. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace HomogeneousLocalization
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι κ : Type} (p : X ⟶ Spec (CommRingCat.of K))
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "H" => actualZariskiLineSectionRing_grade O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u

private theorem mem_den (t : L 1) :
    actualZariskiLineSectionRing_gradeInclusion O u 1 t ∈ H 1 := ⟨t, rfl⟩

theorem read_exhaustive [Finite ι] [X.IsSeparated]
    (hO : ∀ i, IsAffineOpen (O i)) (hu : ∀ i j, IsUnit (u i j)) (t : L 1)
    (y : Γ(X, D t)) : ∃ n, ∃ a, read p O u t n a = y := by
  have hA (i) : IsAffineOpen ((⊤ : X.Opens) ⊓ O i) := by rw [top_inf_eq]; exact hO i
  have hJ (i j) : IsAffineOpen ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) := by
    rw [top_inf_eq]
    exact (hO i).inf (hO j)
  obtain ⟨x, rfl⟩ := actualZariskiLineSectionProj_globalEval_surjective O u t hA hJ hu y
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective H (mem_den O u t) x
  have he : a ∈ G n := by
    change a ∈ H n
    simpa only [nsmul_eq_mul, mul_one, Nat.cast_id] using ha
  exact ⟨n, ⟨a, he⟩, rfl⟩

theorem read_injective [Finite ι] (hO : ∀ i, IsAffineOpen (O i))
    (s t : L 1) {d : κ → ℕ} {o : κ} (B : Frame K G (e 1 s) (e 1 t) d o)
    (n : ℕ) : Function.Injective (read p O u t n) := by
  have hA (i) : IsAffineOpen ((⊤ : X.Opens) ⊓ O i) := by rw [top_inf_eq]; exact hO i
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  have he : a.val ∈ H (n • 1) := by rw [nsmul_eq_mul, mul_one]; exact a.property
  let z : actualZariskiLineSectionRing O u := a.val
  have h : Away.mk H (mem_den O u t) n z he = 0 :=
    actualZariskiLineSectionProj_globalEval_injective O u t hA
      (ha.trans (map_zero _).symm)
  have hv := congrArg HomogeneousLocalization.val h
  rw [Away.val_mk, val_zero, Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff] at hv
  obtain ⟨⟨w, m, rfl⟩, hw⟩ := hv
  apply B.cancel_power n m
  rw [mul_comm]
  exact hw

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
