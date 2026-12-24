import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfacePathWork

/-! A compact surface requires only finitely many local coefficient families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter Metric Set
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace WP.Analysis.PlanarRegularity.Beltrami

variable {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace K] [CompactSpace K]

open MeasureTheory
local notation "𝔻₀" => ball (0 : ℂ) 1
variable {x : E} {H : E → ℂ → ℂ} {S T : Set ℂ}

theorem paste_coefficients {G : ℂ → K} (hg : ContinuousOn G 𝔻₀)
    (h : ∀ u : K, ∃ U ∈ 𝓝 u, ∀ S : Set ℂ, MeasurableSet S → S ⊆ 𝔻₀ →
      MapsTo G S U → Working x H S) : Working x H 𝔻₀ := by
  let good := fun t : Set K => ∃ U : Set K, t ⊆ U ∧ IsOpen U ∧
    ∀ S : Set ℂ, MeasurableSet S → S ⊆ 𝔻₀ → MapsTo G S U → Working x H S
  have hu : good Set.univ := by
    refine (isCompact_univ (X := K)).induction_on (p := good) ?_ ?_ ?_ ?_
    · exact ⟨∅,Subset.rfl,isOpen_empty,fun S _ _ hs =>
        (show S = ∅ from Set.eq_empty_of_forall_notMem fun _ he => hs he).symm ▸ Working.empty⟩
    · rintro s t hst ⟨U,ht,ho,hU⟩
      exact ⟨U,hst.trans ht,ho,hU⟩
    · rintro s t ⟨U,hs,ho,hU⟩ ⟨V,ht,hp,hV⟩
      refine ⟨U ∪ V, union_subset_union hs ht, ho.union hp, ?_⟩
      intro S hS hD hG
      let M := 𝔻₀ ∩ G ⁻¹' U
      have hm : MeasurableSet M :=
        (hg.isOpen_inter_preimage isOpen_ball ho).measurableSet
      have ha := hU (S ∩ M) (hS.inter hm) (inter_subset_left.trans hD) (fun _ hz => hz.2.2)
      have hb := hV (S \ M) (hS.diff hm) (sdiff_subset.trans hD)
        (fun _ hz => (hG hz.1).resolve_left fun he => hz.2 ⟨hD hz.1,he⟩)
      have hc := ha.combine hb (disjoint_left.mpr fun _ ha' hb' => hb'.2 ha'.2)
      rwa [Set.inter_union_sdiff] at hc
    · intro u _
      obtain ⟨U,hU,hf⟩ := h u
      obtain ⟨V,hV,ho,hu⟩ := mem_nhds_iff.mp hU
      exact ⟨V, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu), V, Subset.rfl, ho,
        fun S hs hd ht => hf S hs hd (ht.mono_right hV)⟩
  obtain ⟨U,hU,_,h'⟩ := hu
  exact h' 𝔻₀ measurableSet_ball Subset.rfl (fun _ _ => hU (mem_univ _))

end WP.Analysis.PlanarRegularity.Beltrami
