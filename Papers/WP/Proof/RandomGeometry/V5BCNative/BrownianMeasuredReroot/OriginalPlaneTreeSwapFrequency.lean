import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwapUnique

/-! Transfer the entire critical mass to the maps with exchanged endpoints.
The graph size is unchanged on every sample. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

theorem swap_mass (F : Finset Forest) (hf : ∀ t ∈ F, ∃ u, t = .node 1 u .nil) :
    ∃ G : Finset Forest, (∀ v ∈ G, ∃ u ∈ F, Reversal v u) ∧
      (∑ u ∈ F, treeWeight u) = ∑ v ∈ G, treeWeight v := by
  classical
  have h : ∀ u : Forest, ∃ v, u ∈ F → Reversal v u := by
    intro u
    by_cases hu : u ∈ F
    · obtain ⟨v, hv⟩ := exists_reversal (hf u hu)
      exact ⟨v, fun _ => hv⟩
    · exact ⟨u, fun ht => (hu ht).elim⟩
  choose f he using h
  have hi : Set.InjOn f F := by
    intro t ht u hu htu
    exact (he t ht).unique (htu.symm ▸ he u hu)
  refine ⟨F.image f, ?_, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨u, hu, he u hu⟩
  · rw [Finset.sum_image hi]
    exact Finset.sum_congr rfl fun u hu => by rw [treeWeight, treeWeight, (he u hu).size]

theorem swapped_mass {K R H : ℕ} {D b : ℤ}
    (hK : 10 ^ 100 ≤ K) (hR : 0 < R) (hD : (K : ℤ) * R ≤ D)
    (hA : D ≤ 5000 * band K R) (ps : List ℤ) (hp : ∀ p ∈ ps, legal K R p)
    (hd : band K R + entrance ps.length + H ≤ D)
    (hT : (entrance ps.length : ℤ) + 2 ≤ K * (R : ℤ))
    (hb : 0 < b) (hH : 64 * (H : ℝ) ≤ bonus ps.length * ((b : ℝ) + 1) ^ 2) :
    ∃ G : Finset Forest, (∀ v ∈ G, ∃ u, Reversal v u ∧ Ascent K R D ps 0 u ∧
      smoothScan u 0 (-1) (-(H : ℤ)) b) ∧
      reward ps.length / (band K R : ℝ) ^ 2 ≤ ∑ v ∈ G, treeWeight v := by
  obtain ⟨F, hf, ha⟩ := reverse_mass hK hR hD hA ps hp hd hT hb hH
  obtain ⟨G, hg, he⟩ := swap_mass F (fun t ht => (hf t ht).2.2)
  refine ⟨G, ?_, ha.trans_eq he⟩
  intro v hv
  obtain ⟨u, hu, hr⟩ := hg v hv
  exact ⟨u, hr, (hf u hu).1, (hf u hu).2.1⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
