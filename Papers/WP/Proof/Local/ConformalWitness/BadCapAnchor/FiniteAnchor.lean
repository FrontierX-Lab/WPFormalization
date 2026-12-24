import Papers.WP.Proof.Local.Representation.QuotientArea

/-! The simultaneous anchor bound of (X.4), from the area-null exceptional
set of infinite bad-cap multiplicity on the original complete surface. -/

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Local.ConformalWitness.BadCapAnchor
open WP.V5.Local.Representation

/-- Once the set of points lying in infinitely many such finite-area caps
is physically null, every positive-area core admits a finite area anchor.
The statement holds for every core on the same surface. -/
theorem actual_finite_area_cap_anchor (Γ : SurfaceGroup)
    (Caps : Set (Set (OrbitSurface Γ))) (hCaps : ∀ C∈Caps,area Γ C≠⊤)
    (hNull : area Γ {q | {C∈Caps | q∈C}.Infinite}=0)
    (Y : Set (OrbitSurface Γ)) (hY : area Γ Y≠0) :
    let A := {C∈Caps | Y⊆C}
    A.Finite ∧ sSup ((area Γ) '' A)<⊤ := by
  dsimp only
  let Z := {q | {C∈Caps | q∈C}.Infinite}
  let A := {C∈Caps | Y⊆C}
  have hNot : ¬ Y⊆Z := by
    intro h
    exact hY (measure_mono_null h hNull)
  obtain ⟨q,hqY,hq⟩ := Set.not_subset.mp hNot
  have hQ : {C∈Caps | q∈C}.Finite := Set.not_infinite.mp hq
  have hA : A.Finite := hQ.subset (fun C hC=>⟨hC.1,hC.2 hqY⟩)
  refine ⟨hA,?_⟩
  rcases A.eq_empty_or_nonempty with hE|hNon
  · simp [show {C∈Caps | Y⊆C} = ∅ from hE]
  · obtain ⟨C,hC,hMax⟩ := Set.exists_max_image A (area Γ) hA hNon
    refine (sSup_le ?_).trans_lt (lt_top_iff_ne_top.mpr (hCaps C hC.1))
    rintro _ ⟨D,hD,rfl⟩
    exact hMax D hD

end WP.V5.Local.ConformalWitness.BadCapAnchor
