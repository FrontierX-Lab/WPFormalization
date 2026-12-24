import Papers.WP.Proof.AlgebraicGeometry.ActualAffineSectionRingGroundAlgebra
import Papers.WP.Proof.AlgebraicGeometry.ActualAlgebraFiniteTypeOfComponentRecurrence
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLinePowerSectionPencilRecurrence

/-! A covering pencil and eventual Čech vanishing generate the original
affine-ground section ring by finitely many of its actual power sections. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of R)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

private abbrev P (n : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ n)
local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u

set_option maxRecDepth 3800 in
set_option maxHeartbeats 2700000 in
-- The Čech recurrence lands in the same internal grading, with the two original section generators.
/-- Eventual vanishing in the actual line powers turns their covering pencil
into finite generation of the original affine-ground section algebra. -/
theorem actualAffineSectionRing_finiteType_of_pencil
    [HasExt.{0} (AdditiveSheaves X)] (hu : ∀ i j, IsUnit (u i j))
    {d : ℕ} (hd : 0 < d) (s t : actualZariskiLinePowerSections O u d)
    (hCover : actualZariskiLinePowerSections_nonvanishing O u s ⊔
      actualZariskiLinePowerSections_nonvanishing O u t = ⊤)
    (m : ℕ)
    (hFinite : ∀ n < (m + d) + d, Module.Finite R (actualAffinePowerSections p O u n))
    (hH1 : ∀ n, m ≤ n →
      Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj (P O u n)).H 1)) :
    Algebra.FiniteType R (actualAffineSectionRing p O u) := by
  classical
  let generators : Finset (actualAffineSectionRing p O u) := {e d s, e d t}
  have hSpan : (⨆ n, G n) = ⊤ := (DirectSum.Decomposition.isInternal G).submodule_iSup_eq_top
  refine algebraFiniteType_of_componentRecurrence G generators hd
    (N := (m + d) + d) (by omega) hSpan ?_ ?_
  · intro n hn
    let _ : Module.Finite R (actualAffinePowerSections p O u n) := hFinite n hn
    rw [actualAffineSectionRing_grade_eq_range p O u n, ← Submodule.map_top]
    exact Module.Finite.fg_top.map (e n)
  · intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + d := ⟨n - d, by omega⟩
    rw [actualAffineSectionRing_grade_eq_range p O u ((k + d) + d)]
    rintro _ ⟨w, rfl⟩
    obtain ⟨a, b, hw⟩ := actualZariskiLinePowerSection_pencil_recurrence p O u hu s t
      hCover (hH1 k (by omega)) w
    have hMul {i j : ℕ} (a : actualZariskiLinePowerSections O u i)
        (b : actualZariskiLinePowerSections O u j) :
        e i a * e j b = e (i + j) (actualZariskiLinePowerSections_mul O u a b) :=
      actualZariskiLineSectionRing_of_mul_of O u a b
    have hEq : e ((k + d) + d) w = e d s * e (k + d) a + e d t * e (k + d) b := by
      rw [← hw, map_add, ← hMul a s, ← hMul b t, mul_comm (e (k + d) a),
        mul_comm (e (k + d) b)]
    have hGrade (v : actualAffinePowerSections p O u (k + d)) : e (k + d) v ∈ G (k + d) := by
      rw [actualAffineSectionRing_grade_eq_range p O u (k + d)]
      exact ⟨v, rfl⟩
    rw [hEq]
    apply Submodule.add_mem
    · exact Submodule.subset_span ⟨e d s, by simp [generators], e (k + d) a, hGrade a, rfl⟩
    · exact Submodule.subset_span ⟨e d t, by simp [generators], e (k + d) b, hGrade b, rfl⟩

end WP.AlgebraicGeometry.MarkedCurves
