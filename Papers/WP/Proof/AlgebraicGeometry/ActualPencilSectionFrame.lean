import Papers.WP.Proof.AlgebraicGeometry.ActualPencilSectionConstants
import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLinePencilKoszul

/-! Free homogeneous frames of the actual section ring over a covering pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves.PencilGrad

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}
    (p : X ⟶ Spec (CommRingCat.of K)) (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "A" => actualAffineSectionRing p O u
local notation "G" => actualAffineSectionRing_grade p O u
local notation "e" => actualAffineSectionRing_gradeInclusion p O u
local notation "L" => actualZariskiLinePowerSections O u
local notation "D" => actualZariskiLinePowerSections_nonvanishing O u
private abbrev P (n : ℕ) := actualZariskiGluedLine O (fun i j => u i j ^ n)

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
/-- The section ring of a line with vanishing higher cohomology in positive powers
satisfies the three terms of the exact pencil criterion. -/
theorem exactPencil [HasExt.{0} (AdditiveSheaves X)]
    (hO : iSup O = ⊤) (hu : ∀ i j, IsUnit (u i j))
    (hC : Function.Bijective (affineGroundConstantsTop p))
    (s t : L 1) (hc : D s ⊔ D t = ⊤) (hs : D s ≠ ⊤) (ht : D t ≠ ⊤)
    (hFinite : ∀ n, Module.Finite K (actualAffinePowerSections p O u n))
    (hH1 : ∀ n, 0 < n →
      Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj (P O u n)).H 1)) :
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
    obtain ⟨a, b, h⟩ := actualZariskiLinePowerSection_pencil_recurrence p O u hu
      s t hc (hH1 n hn) z
    refine ⟨e (n + 1) a, mem p O u a, e (n + 1) b, mem p O u b, ?_⟩
    rw [product p O u a s, product p O u b t, ← map_add, h]

/-- The original section ring, with its original grading and its two chosen sections,
has a free homogeneous frame in degrees zero, one and two over the pencil. -/
theorem exists_sectionFrame [HasExt.{0} (AdditiveSheaves X)]
    (hO : iSup O = ⊤) (hu : ∀ i j, IsUnit (u i j))
    (hC : Function.Bijective (affineGroundConstantsTop p))
    (s t : L 1) (hc : D s ⊔ D t = ⊤) (hs : D s ≠ ⊤) (ht : D t ≠ ⊤)
    (hFinite : ∀ n, Module.Finite K (actualAffinePowerSections p O u n))
    (hH1 : ∀ n, 0 < n →
      Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj (P O u n)).H 1)) :
    ∃ m r : ℕ, Module.finrank K (G 1) = 2 + m ∧ Module.finrank K (G 2) = 3 + (m * 2 + r) ∧
      Nonempty (Frame K G (e 1 s) (e 1 t) (weight m r) none) :=
  (exactPencil p O u hO hu hC s t hc hs ht hFinite hH1).exists_frame

end WP.AlgebraicGeometry.MarkedCurves.PencilGrad
