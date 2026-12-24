import Papers.WP.Proof.AlgebraicGeometry.ActualRankOnePowerSectionsLocalization
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilGradedFree

/-! The degree-zero and degree-one conditions for the actual section ring over a field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualAffineSectionRing p O u
local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u

theorem grade_injective (n : ℕ) : Function.Injective (e n) :=
  DirectSum.of_injective (β := L) n

private theorem of_scalar (hO : iSup O = ⊤) (k : K) :
    algebraMap K A k =
      e 0 (actualZariskiLineSectionRing_degreeZeroIso O u hO (affineGroundConstantsTop p k)) :=
  rfl

theorem one_ne (hO : iSup O = ⊤) (hC : Function.Bijective (affineGroundConstantsTop p)) :
    (1 : A) ≠ 0 := by
  intro h
  have he : algebraMap K A 1 = algebraMap K A 0 := by rw [map_one, map_zero, h]
  rw [of_scalar p O u hO, of_scalar p O u hO] at he
  exact one_ne_zero (hC.1 ((actualZariskiLineSectionRing_degreeZeroIso O u hO).injective
    (grade_injective p O u 0 he)))

theorem zero_grade (hO : iSup O = ⊤) (hC : Function.Bijective (affineGroundConstantsTop p)) :
    G 0 = Submodule.span K ({1} : Set A) := by
  rw [actualAffineSectionRing_grade_eq_range]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := (actualZariskiLineSectionRing_degreeZeroIso O u hO).surjective x
    obtain ⟨k, rfl⟩ := hC.2 y
    rw [← of_scalar p O u hO, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨_, (of_scalar p O u hO 1).symm.trans (map_one _)⟩

private theorem proportional (s t : L 1) (k : K)
    (h : e 1 s = algebraMap K A k * e 1 t) : D s ≤ D t := by
  have hm : algebraMap K A k * e 1 t = e 1 ((affineGroundConstantsTop p k) • t) :=
    actualZariskiLineSectionRing_structureMap_mul_of O u (affineGroundConstantsTop p k) 1 t
  have he : s = (affineGroundConstantsTop p k) • t := grade_injective p O u 1 (h.trans hm)
  rw [he, actualZariskiLinePowerSections_nonvanishing_smul]
  exact inf_le_right

private theorem first_left (s t : L 1) (hc : D s ⊔ D t = ⊤) (ht : D t ≠ ⊤)
    (a b : A) (ha : a ∈ Submodule.span K ({1} : Set A))
    (hb : b ∈ Submodule.span K ({1} : Set A)) (h : a * e 1 s + b * e 1 t = 0) : a = 0 := by
  obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp ha
  obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.mp hb
  rw [← Algebra.algebraMap_eq_smul_one] at hx hy
  by_cases h0 : x = 0
  · rw [← hx, h0, map_zero]
  have hs : e 1 s = algebraMap K A (x⁻¹ * -y) * e 1 t := by
    rw [← hx, ← hy] at h
    rw [map_mul, map_neg, mul_assoc, neg_mul, ← eq_neg_of_add_eq_zero_left h,
      ← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul]
  exact (ht ((sup_eq_right.mpr (proportional p O u s t _ hs)).symm.trans hc)).elim

theorem first_relation (hO : iSup O = ⊤) (hC : Function.Bijective (affineGroundConstantsTop p))
    (s t : L 1) (hc : D s ⊔ D t = ⊤) (hs : D s ≠ ⊤) (ht : D t ≠ ⊤)
    (a : A) (ha : a ∈ G 0) (b : A) (hb : b ∈ G 0) (h : a * e 1 s + b * e 1 t = 0) :
    a = 0 ∧ b = 0 := by
  rw [zero_grade p O u hO hC] at ha hb
  exact ⟨first_left p O u s t hc ht a b ha hb h,
    first_left p O u t s ((sup_comm _ _).trans hc) hs b a hb ha ((add_comm _ _).trans h)⟩

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
