import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.NativePlanarAllRanks

/-! The planar allocation index on the actual two components of the cut. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.CompetingCuts

open WP.External WP.Critical

private theorem histogram_side {n r : ℕ} {D : MulticurveCutData n r}
    (R : (dipoleSkeleton r).Realization D) :
    cutCuspHistogram R.cusps 0 =
      Fintype.card {i : Fin n // D.cuspVertex i = R.vertices.symm 0} := by
  rw [cutCuspHistogram_eq_card]
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) (fun _ => R.vertices.eq_symm_apply.symm)

/-- Either original complementary component may be the specified planar side.
The criterion also covers equal genera and equal numbers of labelled cusps. -/
theorem planar_fixed_cusp_index_iff {n r : ℕ} (D : MulticurveCutData n r)
    (hr : 0 < r) (hD : TwoSide D) (a : ℕ) :
    (∃ R : (dipoleSkeleton r).Realization D, R.genus 0 = 0 ∧ cutCuspHistogram R.cusps 0 = a) ↔
      ∃ c : Fin D.components, D.genus c = 0 ∧
        Fintype.card {i : Fin n // D.cuspVertex i = c} = a := by
  constructor
  · rintro ⟨R, hg, ha⟩
    exact ⟨R.vertices.symm 0, hg, (histogram_side R).symm.trans ha⟩
  rintro ⟨c, hg, ha⟩
  let R := twoSideRealization D hr hD
  have hR : ∃ S : (dipoleSkeleton r).Realization D, S.vertices c = 0 := by
    by_cases h : R.vertices c = 0
    · exact ⟨R, h⟩
    refine ⟨reverseDipoleRealization R, ?_⟩
    change (R.vertices c).rev = 0
    rw [show R.vertices c = 1 by omega]
    decide
  obtain ⟨S, hs⟩ := hR
  have he : S.vertices.symm 0 = c := (S.vertices.symm_apply_eq).mpr hs.symm
  refine ⟨S, ?_, ?_⟩
  · change D.genus (S.vertices.symm 0) = 0
    rw [he, hg]
  · rw [histogram_side, he, ha]

end WP.V5.CompetingCuts
