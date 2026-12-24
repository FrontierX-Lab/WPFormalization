import Papers.WP.Proof.AlgebraicGeometry.ActualRelativeFibreFiniteNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneAffinePositiveCoverOfFibreSeparation

/-! On a proper local base it suffices to distinguish points on the closed fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.PrestableLog

variable {R : Type} [CommRing R] [IsLocalRing R] {X : Scheme.{0}} {ι : Type}
  (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
  (q : X ⟶ Spec (CommRingCat.of R)) [IsProper q]

set_option maxHeartbeats 800000 in
-- On the actual section Proj chart the inverse image is the original nonvanishing open.
theorem affine_of_closed_separation
    (hu : ∀ i j, IsUnit (u i j)) (hCover : actualZariskiLineSectionProj_hasPositiveCover O u)
    (hSep : ∀ x y : X, q x = IsLocalRing.closedPoint R → q y = q x → x ≠ y →
      ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
        ¬ (x ∈ actualZariskiLinePowerSections_nonvanishing O u s ↔
          y ∈ actualZariskiLinePowerSections_nonvanishing O u s)) :
    ∀ x : X, ∃ (d : ℕ) (_ : 0 < d) (s : actualZariskiLinePowerSections O u d),
      IsAffineOpen (actualZariskiLinePowerSections_nonvanishing O u s) ∧
        x ∈ actualZariskiLinePowerSections_nonvanishing O u s := by
  let G := actualZariskiLineSectionRing_grade O u
  let f := actualZariskiLineSectionProj_comparison O u hu hCover
  let p := gradedProjToCoefficients G ≫ Spec.map (affineGroundConstantsTop q)
  have hOver : f ≫ p = q := by
    change f ≫ gradedProjToCoefficients G ≫
      Spec.map ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ q.appTop) = _
    rw [← Category.assoc, actualZariskiLineSectionProj_comparison_over O u hu hCover,
      Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
      toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let : IsProper (f ≫ p) := hOver.symm ▸ ‹IsProper q›
  let : IsSeparated p := by unfold p gradedProjToCoefficients; infer_instance
  let : IsProper f := IsProper.of_comp f p
  let z := IsLocalRing.closedPoint R
  have hi : Set.InjOn f (Set.range ((f ≫ p).fiberι z)) := by
    intro x hx y _ hxy
    by_contra hn
    have hq : q x = q y := by
      rw [← hOver]
      exact congrArg p hxy
    rw [Scheme.Hom.range_fiberι, hOver] at hx
    obtain ⟨d, hd, s, hs⟩ := hSep x y hx hq.symm hn
    let a := actualZariskiLineSectionRing_gradeInclusion O u d s
    have hW : f ⁻¹ᵁ Proj.basicOpen G a = actualZariskiLinePowerSections_nonvanishing O u s :=
      actualZariskiLineSectionProj_comparison_preimage O u s hd hu hCover
    apply hs
    rw [← hW]
    change f x ∈ Proj.basicOpen G a ↔ f y ∈ Proj.basicOpen G a
    rw [hxy]
  obtain ⟨V, hz, hV⟩ := exists_isFinite_near_actual_relativeFibre_of_injOn f p z hi
  rw [IsLocalRing.closed_point_mem_iff.mp hz, Scheme.Hom.preimage_top] at hV
  let : IsFinite f := by
    let e := X.isoOfEq (f.preimage_top)
    let i := X.topIso.inv ≫ e.inv
    have he : i ≫ (f ∣_ ⊤) ≫ Scheme.Opens.ι ⊤ = f := by
      rw [morphismRestrict_ι]
      simp [i, e]
    have h₁ : IsFinite i := by unfold i; infer_instance
    have h₂ : IsFinite (Scheme.Opens.ι (⊤ : (Proj G).Opens)) :=
      inferInstanceAs (IsFinite (Proj G).topIso.hom)
    have h₃ : IsFinite (f ∣_ ⊤) := hV
    exact he ▸ (inferInstance : IsFinite (i ≫ (f ∣_ ⊤) ≫ Scheme.Opens.ι ⊤))
  intro x
  obtain ⟨d, hd, s, i, hs⟩ := hCover x
  let a := actualZariskiLineSectionRing_gradeInclusion O u d s
  have ha : a ∈ G d := ⟨s, rfl⟩
  refine ⟨d, hd, s, ?_, Opens.mem_iSup.mpr ⟨i, hs⟩⟩
  rw [← actualZariskiLineSectionProj_comparison_preimage O u s hd hu hCover]
  exact (Proj.isAffineOpen_basicOpen G a ha hd).preimage f
end WP.AlgebraicGeometry.MarkedCurves.PrestableLog
