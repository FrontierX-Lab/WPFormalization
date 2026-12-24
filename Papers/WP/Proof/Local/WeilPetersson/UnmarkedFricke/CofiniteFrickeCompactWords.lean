import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeCofiniteGeometricLimit

/-! At an original cofinite Fricke representation, a compact matrix range
controls a single finite set of original deck words in a neighborhood. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology MeasureTheory
open scoped MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

private theorem actual_marked_fricke_finite_words_in_compact (ρ : Representation R)
    (hDisc : DiscreteTopology ρ.hom.range) (hFaithful : Function.Injective ρ.hom)
    (K : Set PSL2) (hK : IsCompact K) : {w : Deck R.val | ρ.hom w ∈ K}.Finite := by
  let Γ := ρ.hom.range
  let : DiscreteTopology Γ := hDisc
  have hClosed : IsClosed (Γ : Set PSL2) := Subgroup.isClosed_of_discreteTopology
  let incl : Γ → PSL2 := Subtype.val
  have hEmb : IsClosedEmbedding incl := by
    refine ⟨Topology.IsEmbedding.subtypeVal,?_⟩
    have hRange : range incl = (Γ : Set PSL2) := by
      ext g
      exact ⟨fun ⟨x,hx⟩ => hx ▸ x.property, fun hg => ⟨⟨g,hg⟩,rfl⟩⟩
    rwa [hRange]
  have hFin : (incl ⁻¹' K).Finite := (hEmb.isCompact_preimage hK).finite_of_discrete
  let eval (w : Deck R.val) : Γ := ⟨ρ.hom w,⟨w,rfl⟩⟩
  have hInj : Function.Injective eval := fun _ _ h => hFaithful (congrArg incl h)
  change (eval ⁻¹' (incl ⁻¹' K)).Finite
  exact hFin.preimage hInj.injOn

/-- Near each original Fricke point where the geometric limit is the same
marked range, compact physical matrix windows use finitely many deck words. -/
theorem actual_fricke_family_locally_finite_compact_words_of_geometric_limit
    {X : Type*} [TopologicalSpace X] {lengths : X → Fin n → ℝ}
    (ρ : ∀ x, MarkedRepresentation P (lengths x)) (hρ : Continuous (fun x => (ρ x).val))
    (x₀ : X) (K : Set PSL2) (hK : IsCompact K)
    (hLimit : ∀ (F : Filter X) [F.NeBot], Tendsto id F (𝓝 x₀) →
      frickeFamilyGeometricLimitSubgroup F (fun x => (ρ x).val) = (ρ x₀).val.hom.range) :
    ∃ U ∈ 𝓝 x₀, {w : Deck R.val | ∃ x ∈ U, (ρ x).val.hom w ∈ K}.Finite := by
  classical
  let W := {w : Deck R.val | (ρ x₀).val.hom w ∈ K}
  have hWF : W.Finite := actual_marked_fricke_finite_words_in_compact (ρ x₀).val
    (ρ x₀).property.discrete (ρ x₀).property.faithful K hK
  let S := {y : X | ∀ w : Deck R.val, (ρ y).val.hom w ∈ K → w ∈ W}
  suffices hS : S ∈ 𝓝 x₀ by
    exact ⟨S,hS,hWF.subset fun w ⟨ρ,hρ,hw⟩ => hρ w hw⟩
  by_contra hNo
  have hFreq : ∃ᶠ r in 𝓝 x₀, r ∈ Sᶜ := by
    change ¬ {r | ¬ r ∈ Sᶜ} ∈ 𝓝 x₀
    rwa [show {r | ¬ r ∈ Sᶜ} = S by ext r; simp]
  let F := 𝓝 x₀ ⊓ 𝓟 Sᶜ
  let : F.NeBot := frequently_mem_iff_neBot.mp hFreq
  have hBad (r : X) (hr : r ∉ S) :
      ∃ w : Deck R.val, (ρ r).val.hom w ∈ K ∧ w ∉ W := by
    by_contra! h
    exact hr h
  let w (r : X) : Deck R.val :=
    if hr : r ∈ S then 1 else (hBad r hr).choose
  let v (r : X) := (ρ r).val.hom (w r)
  have hFS : Sᶜ ∈ F := le_principal_iff.mp inf_le_right
  have hBadF : ∀ᶠ r in F, v r ∈ K ∧ w r ∉ W := by
    filter_upwards [hFS] with r hr
    have h₀ : r ∉ S := hr
    simpa only [v,w,dite_eq_right h₀] using (hBad r h₀).choose_spec
  have hKV : Filter.map v F ≤ 𝓟 K := le_principal_iff.mpr (hBadF.mono fun _ h => h.1)
  obtain ⟨g,hg,hCluster⟩ := hK.exists_mapClusterPt hKV
  let F' := Filter.comap v (𝓝 g) ⊓ F
  let : F'.NeBot := neBot_inf_comap_iff_map'.mpr hCluster
  have hR : Tendsto (id : X → X) F' (𝓝 x₀) :=
    tendsto_id.mono_left (le_trans (show F' ≤ F from inf_le_right) inf_le_left)
  have hConv : Tendsto v F' (𝓝 g) := map_le_iff_le_comap.mpr inf_le_left
  have hgLim : g ∈ frickeFamilyGeometricLimitSubgroup F' (fun x => (ρ x).val) := ⟨w,hConv⟩
  rw [hLimit F' hR] at hgLim
  obtain ⟨w₀,hw₀⟩ := hgLim
  have hConv₀ : Tendsto v F' (𝓝 ((ρ x₀).val.hom w₀)) := hw₀.symm ▸ hConv
  have hStable := eventually_fricke_family_word_eq_of_convergent_value ρ hρ x₀ id w w₀ hR hConv₀
  have hNot : ∀ᶠ r in F', w r ∉ W := (hBadF.mono fun _ h => h.2).filter_mono inf_le_right
  obtain ⟨r,hr⟩ := (hNot.and hStable).exists
  apply hr.1
  change (ρ x₀).val.hom (w r) ∈ K
  rwa [hr.2,hw₀]

/-- Near a Fricke point with exact geometric limits, a compact set of PSL
matrices uses only finitely many original deck words. -/
theorem actual_fricke_locally_finite_compact_words_of_geometric_limit
    (ρ₀ : MarkedRepresentation P L) (K : Set PSL2) (hK : IsCompact K)
    (hLimit : ∀ (F : Filter (MarkedRepresentation P L)) [F.NeBot], Tendsto id F (𝓝 ρ₀) →
      frickeGeometricLimitSubgroup F id = ρ₀.val.hom.range) :
    ∃ U ∈ 𝓝 ρ₀, {w : Deck R.val | ∃ ρ ∈ U, ρ.val.hom w ∈ K}.Finite :=
  actual_fricke_family_locally_finite_compact_words_of_geometric_limit
    (lengths := fun _ : MarkedRepresentation P L => L) id continuous_subtype_val ρ₀ K hK hLimit

/-- Close to the same actual cofinite geometric representation, any
specified compact set of PSL matrices can be reached by only finitely
many original deck words. -/
theorem actual_cofinite_fricke_locally_finite_compact_words (ρ₀ : MarkedRepresentation P L)
    (hArea : area (markedImage ρ₀) univ ≠ ⊤) (K : Set PSL2) (hK : IsCompact K) :
    ∃ U ∈ 𝓝 ρ₀, {w : Deck R.val | ∃ ρ ∈ U, ρ.val.hom w ∈ K}.Finite :=
  actual_fricke_locally_finite_compact_words_of_geometric_limit ρ₀ K hK
    (fun F _ hF => fricke_geometric_limit_eq_actual_cofinite_range F id ρ₀ hF hArea)

end WP.V5.Local.BorderedSource
