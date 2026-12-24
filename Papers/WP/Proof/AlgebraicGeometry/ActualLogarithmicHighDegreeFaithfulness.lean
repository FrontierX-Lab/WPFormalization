import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjComparison

/-! Recovery of an entire graded section-ring isomorphism from high
degrees. The cancellation is stalkwise and works over nonreduced rings. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X : Scheme.{0}} {ι : Type}
    (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (hu : ∀ i j, IsUnit (u i j)) (hO : actualZariskiLineSectionProj_hasPositiveCover O u)

local notation "Grade" => actualZariskiLinePowerSections O u
local notation "A" => actualZariskiLineSectionRing O u
local notation "G" => actualZariskiLineSectionRing_grade O u

private abbrev window (i : ι) := (⊤ : X.Opens) ⊓ O i

include hu hO in
private theorem unitSectionAt (i : ι) (x : X) (hx : x ∈ window O i) :
    ∃ d, 0 < d ∧ ∃ s : Grade d, IsUnit (X.presheaf.germ (window O i) x hx (s.val i)) := by
  obtain ⟨d, hd, s, j, hj⟩ := hO x
  have hj' : x ∈ window O j := X.basicOpen_le (f := s.val j) hj
  have h : x ∈ ((⊤ : X.Opens) ⊓ (O i ⊓ O j)) ⊓
      actualZariskiLinePowerSections_chartOpen O u (d := d) s j :=
    ⟨⟨hx.1, hx.2, hj'.2⟩, hj⟩
  rw [← actualZariskiLinePowerSections_chartOpen_overlap O u (d := d) s i j (hu i j)] at h
  exact ⟨d, hd, s, (X.mem_basicOpen (s.val i) x hx).mp h.2⟩

include hu hO in
/-- Two sections in the same degree coincide if multiplying by every
section of sufficiently high degree gives the same answer. -/
theorem actualZariskiLineSectionRing_high_mul_cancel (m n : ℕ)
    {a b : A} (ha : a ∈ G n) (hb : b ∈ G n)
    (h : ∀ k, m ≤ k → ∀ y ∈ G k, y * a = y * b) : a = b := by
  obtain ⟨s, rfl⟩ := ha
  obtain ⟨t, rfl⟩ := hb
  change DirectSum.of Grade n s = DirectSum.of Grade n t
  apply congrArg (DirectSum.of Grade n)
  apply Subtype.ext
  funext i
  apply TopCat.Presheaf.section_ext X.sheaf
  intro x hx
  obtain ⟨d, hd, z, hz⟩ := unitSectionAt O u hu hO i x hx
  let y : A := actualZariskiLineSectionRing_gradeInclusion O u d z
  have hy : y ∈ G d := ⟨z, rfl⟩
  have hm : m ≤ m • d := by
    rw [smul_eq_mul]
    exact Nat.le_mul_of_pos_right m hd
  have he := h _ hm _ (SetLike.pow_mem_graded m hy)
  let g := (X.presheaf.germ (window O i) x hx).hom
  have hz' : g (z.val i) ^ m * g (s.val i) = g (z.val i) ^ m * g (t.val i) := by
    let c := actualZariskiLineSectionRing_chart O u i
    have coeff (k : ℕ) (a : Grade k) :
        c (actualZariskiLineSectionRing_gradeInclusion O u k a) = a.val i :=
      actualZariskiLineSectionRing_chart_of O u i k a
    have h₀ := congrArg c he
    simp only [y, map_mul, map_pow, coeff] at h₀
    simpa only [map_mul, map_pow] using congrArg g h₀
  exact (hz.pow m).mul_left_cancel hz'

include hu hO in
/-- Agreement in every sufficiently high degree determines a graded
isomorphism of the actual section ring on all homogeneous summands. -/
theorem actualZariskiLineSectionRing_iso_ext_high {B : Type} [CommRing B]
    (f g : A ≃+* B) (hG : ∀ n x, x ∈ G n → g.symm (f x) ∈ G n)
    (m : ℕ) (h : ∀ k, m ≤ k → ∀ y ∈ G k, f y = g y) : f = g := by
  apply RingEquiv.ext
  intro x
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | of n s =>
    let a : A := DirectSum.of Grade n s
    have ha : a ∈ G n := ⟨s, rfl⟩
    apply g.symm.injective
    change g.symm (f a) = g.symm (g a)
    rw [g.symm_apply_apply]
    apply actualZariskiLineSectionRing_high_mul_cancel O u hu hO m n (hG n a ha) ha
    intro k hk y hy
    apply g.injective
    rw [map_mul, g.apply_symm_apply, ← h k hk y hy, ← map_mul]
    exact h (k+n) (hk.trans (Nat.le_add_right _ _)) _ (SetLike.mul_mem_graded hy ha)

end WP.AlgebraicGeometry.MarkedCurves
