import Papers.WP.Proof.Analysis.Painleve.PainleveGermTopology

noncomputable section
namespace WP.Analysis.PainleveGerms.SolutionGerm
open Set Filter
open scoped Topology

/-- A base-continuous map locally represented by actual solution sections is
continuous for the actual generated continuation-space topology. -/
theorem continuousOn_of_local_sections {X : Type*} [TopologicalSpace X] {Γ : X → SolutionGerm}
    {S : Set X} (hbase : ContinuousOn (fun t => (Γ t).point) S)
    (hsec : ∀ t∈S, ∃ (f : ℂ → ℂ) (U : Set ℂ),
      Γ t∈sectionSet f U ∧ ∀ᶠ s in 𝓝[S] t, Γ s∈sectionSet f U) :
    ContinuousOn Γ S := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_generateFrom_iff.mpr
  rintro W ⟨g,V,hV,_hg,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨f,U,hft,hnear⟩ := hsec t t.2
  have ht' : Γ t∈sectionSet g V := ht
  have hefg : f =ᶠ[𝓝 (Γ t).point] g := Filter.Germ.coe_eq.mp (hft.2.symm.trans ht'.2)
  have hVevent : ∀ᶠ z in 𝓝 (Γ t).point, z∈V := hV.mem_nhds ht'.1
  have hbaseNear : ∀ᶠ s in 𝓝[S] (t : X),
      (Γ s).point∈V ∧ f =ᶠ[𝓝 (Γ s).point] g :=
    hbase t t.2 (hVevent.and hefg.eventually_nhds)
  rw [nhdsWithin_eq_map_subtype_coe t.2] at hnear hbaseNear
  filter_upwards [hnear,hbaseNear] with s hs hb
  exact ⟨hb.1,hs.2.trans (Filter.Germ.coe_eq.mpr hb.2)⟩

end WP.Analysis.PainleveGerms.SolutionGerm
