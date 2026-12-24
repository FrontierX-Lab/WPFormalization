import Papers.WP.Proof.Geometry.ActualCuspCutoff.MeshWeights
/-! Small weighted nets exist on all compact surfaces with the indicated frame. -/
noncomputable section
set_option autoImplicit false
open Real Metric Set
open scoped InnerProductSpace ComplexConjugate

namespace WP.V5.Spectral.PlanarCutoffs.Mesh

namespace Net

variable {X V : Type*} [MetricSpace X] {δ ε : ℝ} {F : Frame X δ ε}
variable {N : Net F V} {w : V → ℝ} {x y z : X} {i j k l : V} {s t : ℝ}

theorem exists_net [CompactSpace X] (F : Frame X δ ε) :
    ∃ S : Set X, S.Finite ∧ Nonempty (Net F S) := by
  let A := {s : Set X | ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ F.d x y}
  obtain ⟨S, hs, hm⟩ := zorn_subset A (by
    intro c hc hchain
    refine ⟨⋃₀ c, ?_, fun t ht => subset_sUnion_of_mem ht⟩
    intro x hx y hy h
    obtain ⟨a, ha, hax⟩ := mem_sUnion.mp hx
    obtain ⟨b, hb, hby⟩ := mem_sUnion.mp hy
    obtain ⟨d, hd, had, hbd⟩ := hchain.directedOn a ha b hb
    exact hc hd _ (had hax) _ (hbd hby) h)
  obtain ⟨t, ht, hc⟩ := Metric.totallyBounded_iff.mp
    (isCompact_univ (X := X)).totallyBounded _ (half_pos F.scale)
  have hc' (x : X) : ∃ y ∈ t, dist x y < δ / 2 := by
    simpa using hc (mem_univ x)
  choose f hf hf' using hc'
  have hfin : S.Finite := by
    apply Set.Finite.of_injOn (f := f) (fun a _ => hf a) _ ht
    intro a ha b hb he
    by_contra hn
    have hab : 1 ≤ F.d a b := hs _ ha _ hb hn
    rw [F.eq, le_div_iff₀ F.scale] at hab
    have h := hf' a
    rw [he] at h
    linarith [hf' b, dist_triangle_right a b (f b)]
  refine ⟨S, hfin, ⟨⟨Subtype.val, fun a b h => hs _ a.property _ b.property
    (fun he => h (Subtype.ext he)), ?_⟩⟩⟩
  intro x
  by_contra! h
  have hx : insert x S ∈ A := by
    intro a ha b hb hne
    rcases mem_insert_iff.mp ha with rfl | ha₁ <;> rcases mem_insert_iff.mp hb with rfl | hb₁
    · exact (hne rfl).elim
    · exact (h ⟨b, hb₁⟩).le
    · rw [F.comm]; exact (h ⟨a, ha₁⟩).le
    · exact hs _ ha₁ _ hb₁ hne
  have hx' : x ∈ S := hm hx (subset_insert x S) (mem_insert x S)
  have := h ⟨x, hx'⟩
  norm_num at this

open Classical in
theorem choose_on (N : Net F V) (he : ε ≤ margin) (S : Finset V) :
    ∃ w : V → ℝ, Good w ∧ ∀ x t, (S.filter (N.close w x t (10 ^ 11 * ε))).card ≤ 3 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun i => ⟨le_rfl, by norm_num⟩, by simp⟩
  | @insert l S hl ih =>
    obtain ⟨w, hw, h⟩ := ih
    obtain ⟨u, hu, hu'⟩ := N.choose_weight hw he l
    let v := Function.update w l u
    have hv (i : V) (hi : i ∈ S) : v i = w i :=
      Function.update_of_ne (fun h : i = l => hl (h ▸ hi)) _ _
    refine ⟨v, ?_, fun x t => ?_⟩
    · intro i
      by_cases hi : i = l
      · simpa only [hi, v, Function.update_self] using hu
      · simpa only [v, Function.update_of_ne hi] using hw i
    · have hh : S.filter (N.close v x t (10 ^ 11 * ε)) = S.filter (N.close w x t (10 ^ 11 * ε)) :=
        Finset.filter_congr fun i hi => by simp only [close, power, hv i hi]
      rw [Finset.filter_insert, hh]
      split
      · rename_i hyes
        apply (Finset.card_insert_le _ _).trans
        suffices hsmall : (S.filter (N.close w x t (10 ^ 11 * ε))).card ≤ 2 by omega
        by_contra! hbig
        obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := Finset.two_lt_card_iff.mp hbig
        exact hu' i j k ⟨x, t, ⟨hij, hik, hjk, (Finset.mem_filter.mp hi).2,
          (Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2⟩, hyes.1,
          by simpa only [power, v, Function.update_self] using hyes.2⟩
      · exact h x t

theorem choose_protected [Finite V] (N : Net F V) (he : ε ≤ margin) :
    ∃ w, Good w ∧ N.protectedSites w := by
  classical
  let := Fintype.ofFinite V
  obtain ⟨w, hw, h⟩ := N.choose_on he Finset.univ
  refine ⟨w, hw, ?_⟩
  intro x t i j k l hij hik hjk hli hlj hlk hi hj hk hl
  have hh : ({l, i, j, k} : Finset V) ⊆ Finset.univ.filter (N.close w x t (10 ^ 11 * ε)) := by
    simp [Finset.insert_subset_iff, hi, hj, hk, hl]
  have hu := (Finset.card_le_card hh).trans (h x t)
  simp [Finset.card_insert_of_notMem, hij, hik, hjk, hli, hlj, hlk] at hu

end Net
end WP.V5.Spectral.PlanarCutoffs.Mesh
