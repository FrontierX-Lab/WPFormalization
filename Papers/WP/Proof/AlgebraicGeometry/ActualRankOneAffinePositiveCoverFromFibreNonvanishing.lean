import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneAffinePositiveCoverOfFibreSeparation

/-! Genuine fibre sections give an affine positive cover when the
needed positive powers lift along the original residue fibre maps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace WP.AlgebraicGeometry

variable {R : Type} [CommRing R] {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
  (q : X ⟶ Spec (CommRingCat.of R)) [IsProper q]

private abbrev fibreOpen (z : Spec (CommRingCat.of R)) (i : ι) := q.fiberι z ⁻¹ᵁ O i
private abbrev fibreTransition (z : Spec (CommRingCat.of R)) :=
  actualZariskiGluedLine_restrictTransition O u (q.fiberι z)
private abbrev fibrePower (z : Spec (CommRingCat.of R)) (d : ℕ) :=
  actualZariskiLinePowerSections (fibreOpen O q z) (fibreTransition O u q z) d
private abbrev fibreNonvanishing {z : Spec (CommRingCat.of R)} {d : ℕ}
    (s : fibrePower O u q z d) :=
  actualZariskiLinePowerSections_nonvanishing (fibreOpen O q z) (fibreTransition O u q z) s

set_option maxHeartbeats 800000 in
-- Recover generation and separation on the total scheme from the literal fibre sections.
/-- If each original residue fibre sees the same positive nonvanishing
opens under global section pullback, fibre generation and separation produce an affine cover. -/
theorem actualZariskiLineSectionProj_affinePositiveCover_of_fibreNonvanishing
    (hu : ∀ i j, IsUnit (u i j))
    (m : Spec (CommRingCat.of R) → ℕ)
    (hLift : ∀ z d, m z ≤ d → ∀ s : fibrePower O u q z d,
      ∃ a : actualZariskiLinePowerSections O u d,
        fibreNonvanishing O u q (actualZariskiLinePowerSections_pullback O u (q.fiberι z) d a) =
          fibreNonvanishing O u q s)
    (hGen : ∀ z (x : q.fiber z), ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d)
      (s : fibrePower O u q z d), x ∈ fibreNonvanishing O u q s)
    (hSep : ∀ z (x y : q.fiber z), x ≠ y →
      ∃ (d : ℕ) (_ : 0 < d) (_ : m z ≤ d) (s : fibrePower O u q z d),
        ¬ (x ∈ fibreNonvanishing O u q s ↔ y ∈ fibreNonvanishing O u q s)) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing O u s := by
  have hOrigin (z : Spec (CommRingCat.of R)) (x : X) (hx : q x = z) :
      ∃ t : q.fiber z, q.fiberι z t = x := by
    change x ∈ Set.range (q.fiberι z)
    rw [q.range_fiberι]
    exact hx
  have hCover : actualZariskiLineSectionProj_hasPositiveCover O u := by
    intro x
    obtain ⟨t, ht⟩ := hOrigin (q x) x rfl
    obtain ⟨d, hd, hm, s, hs⟩ := hGen (q x) t
    obtain ⟨a, ha⟩ := hLift (q x) d hm s
    have h := actualZariskiLinePowerSections_nonvanishing_pullback O u (q.fiberι (q x)) a
    change fibreNonvanishing O u q
      (actualZariskiLinePowerSections_pullback O u (q.fiberι (q x)) d a) = _ at h
    have h := ha.symm.trans h
    have hx : x ∈ actualZariskiLinePowerSections_nonvanishing O u a := by
      rw [← ht]
      exact h.le hs
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    exact ⟨d, hd, a, i, hi⟩
  apply actualZariskiLineSectionProj_affinePositiveCover_of_fibreSeparation O u q hu hCover
  intro x y hq hne
  let z := q x
  obtain ⟨s, hs⟩ := hOrigin z x rfl
  obtain ⟨t, ht⟩ := hOrigin z y hq.symm
  have hst : s ≠ t := fun he => hne (hs.symm.trans ((congrArg (q.fiberι z) he).trans ht))
  obtain ⟨d, hd, hm, b, hb⟩ := hSep z s t hst
  obtain ⟨a, ha⟩ := hLift z d hm b
  have h := actualZariskiLinePowerSections_nonvanishing_pullback O u (q.fiberι z) a
  change fibreNonvanishing O u q
    (actualZariskiLinePowerSections_pullback O u (q.fiberι z) d a) = _ at h
  have h := ha.symm.trans h
  refine ⟨d, hd, a, fun he => hb ?_⟩
  rw [show fibreNonvanishing O u q b = _ from h]
  change q.fiberι z s ∈ actualZariskiLinePowerSections_nonvanishing O u a ↔
    q.fiberι z t ∈ actualZariskiLinePowerSections_nonvanishing O u a
  rwa [hs, ht]

end WP.AlgebraicGeometry
