import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeWallCapacity

/-! Exact multiplication of the four independent weights on a first-hit
ancestral decomposition, including the ordered edge increment. -/

noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width

def attached (L R : Forest → Prop) (C : Fin 3 → Forest → Prop) (u : Forest) : Prop :=
  ∃ (l : Forest) (i : Fin 3) (t r : Forest), L l ∧ C i t ∧ R r ∧ graft l i t r = u

private abbrev Packet := Σ _ : Fin 3, Forest × Forest × Forest

private def pack (p : Packet) : Forest := graft p.2.1 p.1 p.2.2.1 p.2.2.2

private def packets (L R : Forest → Prop) (C : Fin 3 → Forest → Prop) (n : ℕ) :=
  Finset.univ.sigma fun i : Fin 3 => selects L n ×ˢ selects (C i) n ×ˢ selects R n

private theorem packet_mem {L R : Forest → Prop} {C : Fin 3 → Forest → Prop} {n : ℕ}
    {a : Packet} (h : a ∈ packets L R C n) : L a.2.1 ∧ C a.1 a.2.2.1 ∧ R a.2.2.2 := by
  obtain ⟨hl, hu⟩ := Finset.mem_product.mp (Finset.mem_sigma.mp h).2
  obtain ⟨ht, hr⟩ := Finset.mem_product.mp hu
  exact ⟨selects_spec hl, selects_spec ht, selects_spec hr⟩

private theorem packets_bound (L R : Forest → Prop) (C : Fin 3 → Forest → Prop)
    {x y : ℤ} (hl : ∀ t, L t → y < floorLabel t x)
    (ht : ∀ i t, C i t → floorLabel t (offspring x i) ≤ y) (n : ℕ) :
    (∑ l ∈ selects L n, treeWeight l) *
        (∑ i : Fin 3, ∑ t ∈ selects (C i) n, treeWeight t) *
        (∑ r ∈ selects R n, treeWeight r) / 12 ≤ amount (attached L R C) := by
  have hi : Set.InjOn pack (packets L R C n) := by
    rintro ⟨i, l, t, r⟩ ha ⟨j, u, v, w⟩ hb he
    obtain ⟨hl₁, ht₁, _⟩ := packet_mem ha
    obtain ⟨hl₂, ht₂, _⟩ := packet_mem hb
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      graft_unique (hl l hl₁) (hl u hl₂) (ht i t ht₁) (ht j v ht₂) he
    rfl
  refine le_trans ?_ (amount_finite ((packets L R C n).image pack) ?_)
  · rw [Finset.sum_image hi, packets, Finset.sum_sigma, mul_right_comm, Finset.mul_sum,
      Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_product]
    simp only [Finset.sum_product, pack, graft_weight, ← Finset.sum_div,
      ← Finset.mul_sum, ← Finset.sum_mul, mul_assoc]
    exact le_of_eq (by ring)
  · intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨h₁, h₂, h₃⟩ := packet_mem hp
    exact ⟨p.2.1, p.1, p.2.2.1, p.2.2.2, h₁, h₂, h₃, rfl⟩

theorem attached_lower (L R : Forest → Prop) (C : Fin 3 → Forest → Prop)
    {x y : ℤ} (hl : ∀ t, L t → y < floorLabel t x)
    (ht : ∀ i t, C i t → floorLabel t (offspring x i) ≤ y) :
    amount L * (∑ i : Fin 3, amount (C i)) * amount R / 12 ≤ amount (attached L R C) := by
  have h := tendsto_finsetSum Finset.univ fun i _ => selects_sum (C i)
  exact le_of_tendsto' ((((selects_sum L).mul h).mul (selects_sum R)).div_const 12)
    (packets_bound L R C hl ht)

theorem attached_disjoint (L R R' : Forest → Prop) (C C' : Fin 3 → Forest → Prop)
    {x y : ℤ} (hl : ∀ t, L t → y < floorLabel t x)
    (ht : ∀ i t, C i t → floorLabel t (offspring x i) ≤ y)
    (ht' : ∀ i t, C' i t → floorLabel t (offspring x i) ≤ y)
    (hr : ∀ t, R t → ¬R' t) : ∀ u, attached L R C u → ¬ attached L R' C' u := by
  rintro u ⟨l, i, t, r, hl₁, ht₁, hr₁, rfl⟩ ⟨l', j, t', r', hl₂, ht₂, hr₂, he⟩
  have hg := graft_unique (hl l' hl₂) (hl l hl₁) (ht' j t' ht₂) (ht i t ht₁) he
  exact hr r hr₁ (hg.2.2.2 ▸ hr₂)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
