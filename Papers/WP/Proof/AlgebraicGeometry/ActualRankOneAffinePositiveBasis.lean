import Papers.WP.Proof.AlgebraicGeometry.ActualZariskiLineSectionProjAffineSubcover

/-! Once affine positive sections cover the original proper scheme, their
powers of arbitrarily large degree give a basis on that same scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type} [Finite ι]
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))

local notation "Grade" => actualZariskiLinePowerSections O u
local notation "G" => actualZariskiLineSectionRing_grade O u
local notation "W" => actualZariskiLinePowerSections_nonvanishing O u

private abbrev C (i : ι) := (⊤ : X.Opens) ⊓ O i
private abbrev J (i j : ι) := (⊤ : X.Opens) ⊓ (O i ⊓ O j)
private abbrev coeff {d : ℕ} (s : Grade d) := actualZariskiLineSectionRing_gradeInclusion O u d s

variable (hAffine : ∀ i, IsAffineOpen (C O i)) (hOverlap : ∀ i j, IsAffineOpen (J O i j))
  (hu : ∀ i j, IsUnit (u i j)) (q : X ⟶ Spec (CommRingCat.of R)) [IsProper q]

include hAffine hOverlap hu q
set_option maxHeartbeats 950000 in
-- Recover the original basic opens in the homogeneous comparison, then raise the degree.
/-- A cover by affine positive section opens gives a basis of actual
nonvanishing opens with section degree above any specified bound. -/
theorem actualZariskiLinePowerSections_basis_of_affinePositiveSubcover
    (hCover : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : Grade d),
      IsAffineOpen (W s) ∧ x ∈ W s) (m : ℕ)
    {x : X} {V : X.Opens} (hx : x ∈ V) :
    ∃ (d : ℕ) (_ : 0 < d) (_ : m ≤ d) (s : Grade d), x ∈ W s ∧ W s ≤ V := by
  have hc : actualZariskiLineSectionProj_hasPositiveCover O u := by
    intro y
    obtain ⟨d, hd, s, _, hy⟩ := hCover y
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hy
    exact ⟨d, hd, s, i, hi⟩
  let f := actualZariskiLineSectionProj_comparison O u hu hc
  let : IsIso f := actualZariskiLineSectionProj_isIso_of_affinePositiveSubcover O u
    hAffine hOverlap hu q hCover
  have hfx : f x ∈ f ''ᵁ V := ⟨x, hx, rfl⟩
  obtain ⟨d, hd, s, hs, hsV⟩ := actualZariskiLineSectionProj_positive_basis O u hfx
  let n := m + 1
  let a : G (n * d) := ⟨(coeff O u s) ^ n, SetLike.pow_mem_graded n (show coeff O u s ∈ G d from
    ⟨s, rfl⟩)⟩
  let t := (actualZariskiLineSectionRing_gradeEquiv O u (n * d)).symm a
  have ht : coeff O u t = (coeff O u s) ^ n :=
    congrArg Subtype.val ((actualZariskiLineSectionRing_gradeEquiv O u _).apply_symm_apply a)
  have hn : 0 < n := Nat.succ_pos m
  have hnd : 0 < n * d := Nat.mul_pos hn hd
  have hdeg : m ≤ n * d := le_trans (Nat.le_succ m) (Nat.le_mul_of_pos_right n hd)
  have hPull : f ⁻¹ᵁ Proj.basicOpen G (coeff O u s) = W t := by
    rw [← actualZariskiLineSectionProj_comparison_preimage O u t hnd hu hc]
    change f ⁻¹ᵁ Proj.basicOpen G (coeff O u s) = f ⁻¹ᵁ Proj.basicOpen G (coeff O u t)
    rw [ht, Proj.basicOpen_pow G _ n hn]
  refine ⟨n * d, hnd, hdeg, t, hPull ▸ hs, ?_⟩
  rw [← hPull, ← f.preimage_image_eq V]
  exact f.preimage_mono hsV

/-- The original positive powered sections above any degree bound
separate all scheme points whenever affine nonvanishing opens cover. -/
theorem actualZariskiLinePowerSections_separates_of_affinePositiveSubcover
    (hCover : ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : Grade d),
      IsAffineOpen (W s) ∧ x ∈ W s)
    (m : ℕ) {x y : X} (hxy : x ≠ y) :
    ∃ (d : ℕ) (_ : 0 < d) (_ : m ≤ d) (s : Grade d), ¬ (x ∈ W s ↔ y ∈ W s) := by
  obtain ⟨V, hV, h⟩ := exists_isOpen_xor_mem hxy
  let U : X.Opens := ⟨V, hV⟩
  rcases h with h | h
  · obtain ⟨d, hd, hm, s, hs, hU⟩ :=
      actualZariskiLinePowerSections_basis_of_affinePositiveSubcover O u hAffine hOverlap hu q
        hCover m (V := U) h.1
    exact ⟨d, hd, hm, s, fun e => h.2 (hU (e.mp hs))⟩
  · obtain ⟨d, hd, hm, s, hs, hU⟩ :=
      actualZariskiLinePowerSections_basis_of_affinePositiveSubcover O u hAffine hOverlap hu q
        hCover m (V := U) h.1
    exact ⟨d, hd, hm, s, fun e => h.2 (hU (e.mpr hs))⟩

end WP.AlgebraicGeometry
