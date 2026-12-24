import Papers.WP.Proof.Critical.CutCuspLabels

noncomputable section
set_option autoImplicit false
open scoped Classical BigOperators
namespace WP.V5.Stage1.FullPairPhysical
open WP.Critical

/-- Every feasible original cusp histogram has a genuine individually
labelled cusp assignment, including n=0 and zero coordinate fibres. -/
theorem exists_original_cusp_labels (n Q:ℕ)(a:Fin Q→₀ℕ)(ha:a.sum (fun _ m=>m)=n):
    ∃cs:Fin n→Fin Q,cutCuspHistogram cs=a:=by
  have hr:0<(((Finset.univ:Finset (Fin n→Fin Q)).filter
      (fun cs=>cutCuspHistogram cs=a)).card:ℝ):=by
    rw [cutCuspLabels_card_real n Q a ha]
    exact div_pos (by positivity) (by positivity)
  have hn:0<((Finset.univ:Finset (Fin n→Fin Q)).filter
      (fun cs=>cutCuspHistogram cs=a)).card:=by exact_mod_cast hr
  obtain ⟨cs,hcs⟩:=Finset.card_pos.mp hn
  exact ⟨cs,(Finset.mem_filter.mp hcs).2⟩

end WP.V5.Stage1.FullPairPhysical
