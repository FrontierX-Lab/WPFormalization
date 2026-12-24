import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSectionFrame

/-! The algebraic recurrence criterion, independent of a chosen source of vanishing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

open PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualAffineSectionRing p O u
local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u

private theorem mem {n : ℕ} (x : L n) : e n x ∈ G n := by
  rw [actualAffineSectionRing_grade_eq_range]
  exact ⟨x, rfl⟩

private theorem product {n m : ℕ} (x : L n) (y : L m) :
    e n x * e m y = e (n + m) (actualZariskiLinePowerSections_mul O u x y) :=
  actualZariskiLineSectionRing_of_mul_of O u x y

private theorem product_mem (s : L 1) (n : ℕ) (x : A) (hx : x ∈ G n) :
    x * e 1 s ∈ G (n + 1) := by
  rw [actualAffineSectionRing_grade_eq_range] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [product p O u y s]
  exact mem p O u _

private theorem detect (hu : ∀ i j, IsUnit (u i j)) (s t : L 1) (hc : D s ⊔ D t = ⊤)
    (n : ℕ) (x : A) (hx : x ∈ G n) (hs : x * e 1 s = 0) (ht : x * e 1 t = 0) : x = 0 := by
  rw [actualAffineSectionRing_grade_eq_range] at hx
  obtain ⟨y, rfl⟩ := hx
  rw [product p O u y s] at hs
  rw [product p O u y t] at ht
  have he := koszul_detect p O u hu s t hc y
    (grade_injective p O u _ (hs.trans (map_zero _).symm))
    (grade_injective p O u _ (ht.trans (map_zero _).symm))
  rw [he, map_zero]

private theorem relation (hu : ∀ i j, IsUnit (u i j)) (s t : L 1) (hc : D s ⊔ D t = ⊤)
    (n : ℕ) (a : A) (ha : a ∈ G (n + 1)) (b : A) (hb : b ∈ G (n + 1))
    (h : a * e 1 s + b * e 1 t = 0) :
    ∃ x ∈ G n, x * e 1 t = a ∧ -(x * e 1 s) = b := by
  have hb' : -b ∈ G (n + 1) := (G _).neg_mem hb
  rw [actualAffineSectionRing_grade_eq_range] at ha hb'
  obtain ⟨y, rfl⟩ := ha
  obtain ⟨z, hz⟩ := hb'
  have h' : e (n + 1) y * e 1 s = e (n + 1) z * e 1 t := by
    rw [hz, neg_mul]
    exact eq_neg_of_add_eq_zero_left h
  rw [product p O u y s, product p O u z t] at h'
  obtain ⟨x, hx, hx'⟩ := koszul_relation p O u hu (n := n) s t hc y z
    (grade_injective p O u _ h')
  refine ⟨e n x, mem p O u x, ?_, ?_⟩
  · rw [product p O u x t, hx]
  · rw [product p O u x s, hx', hz, neg_neg]

set_option maxHeartbeats 750000 in
-- Identify the ambient graded components with the sheaf sections in each condition.
/-- The section recurrence suffices for exactness over a covering pencil. -/
theorem exact_of_recurrence
    (hO : iSup O = ⊤) (hu : ∀ i j, IsUnit (u i j))
    (hC : Function.Bijective (affineGroundConstantsTop p))
    (s t : L 1) (hc : D s ⊔ D t = ⊤) (hs : D s ≠ ⊤) (ht : D t ≠ ⊤)
    (hFinite : ∀ n, Module.Finite K (actualAffinePowerSections p O u n))
    (hRec : ∀ n, 0 < n → ∀ w : L (n + 1 + 1), ∃ x y : L (n + 1),
      actualZariskiLinePowerSections_mul O u x s +
        actualZariskiLinePowerSections_mul O u y t = w) :
    ExactPencil K G (e 1 s) (e 1 t) := by
  refine ⟨?_, zero_grade p O u hO hC, one_ne p O u hO hC,
    product_mem p O u s, product_mem p O u t, first_relation p O u hO hC s t hc hs ht,
    detect p O u hu s t hc, relation p O u hu s t hc, ?_⟩
  · intro n
    rw [actualAffineSectionRing_grade_eq_range]
    let _ := hFinite n
    exact Module.Finite.range (e n)
  · intro n hn w hw
    rw [actualAffineSectionRing_grade_eq_range] at hw
    obtain ⟨z, rfl⟩ := hw
    obtain ⟨a, b, h⟩ := hRec n hn z
    refine ⟨e (n + 1) a, mem p O u a, e (n + 1) b, mem p O u b, ?_⟩
    rw [product p O u a s, product p O u b t, ← map_add, h]

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
