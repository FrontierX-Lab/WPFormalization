import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedCutoffSaturation

/-! A finite layer of cutoffs covering the remaining compact part of a
target support, disjoint from all previously selected closed cores. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable {R : P.Pairs} {i j : Index Y} {x : Model d} {K : Set (Model d)}

namespace Cutoff

theorem active_open (R : P.Pairs) (u : Cutoff P) (i : Index Y) :
    IsOpen {z | z ∈ (P i).coordinates.domain ∧ u.active i z} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  filter_upwards [(P i).coordinates.isOpen.mem_nhds hz.1,
    u.meets_open (R := R) le_rfl hz.1 (u.active_iff.mp hz.2)] with y hy hy'
  exact ⟨hy, u.active_iff.mpr hy'⟩

variable {J : Type} (R : P.Pairs) (U : J → Cutoff P) (s : Set J)
    (hs : s.Finite)

include R hs in
private theorem avoid (hx : x ∈ (P i).coordinates.domain)
    (h : ∀ a ∈ s, ¬(U a).active i x) :
    ∃ v : Cutoff P, v.active i x ∧ ∀ a ∈ s, ∀ j y, v.active j y → ¬(U a).high j y := by
  have he : ∀ᶠ z in 𝓝 x, ∀ a ∈ s, ¬(U a).high i z :=
    (eventually_all_finite hs).mpr fun a ha =>
      (U a).high_closed (R := R) hx fun hu => h a ha ((U a).active_of_high hu)
  let V := {z | z ∈ (P i).coordinates.domain ∧ ∀ a ∈ s, ¬(U a).high i z}
  have hv : V ∈ 𝓝 x := ((P i).coordinates.isOpen.eventually_mem hx).and he
  obtain ⟨v, hj, hp, hw⟩ := cutoff_at P i x hv (fun _ hz => hz.1)
  refine ⟨v, v.active_iff.mpr ⟨x, v.supported x (by rw [hw]; norm_num),
    by rw [hw]; norm_num, ?_⟩, ?_⟩
  · rw [hj]
    exact ⟨𝟙 _⟩
  · intro a ha j y hy hnot
    obtain ⟨z, hz, _, ⟨e⟩⟩ := v.active_iff.mp hy
    have ht : (U a).high v.target z := (U a).high_transfer (inv e) hnot
    rw [hj] at ht
    exact (hp hz).2 a ha ht

include R hs in
theorem layer (u : Cutoff P) :
    ∃ t : Finset (Cutoff P),
      (∀ i x, u.active i x → (∀ a ∈ s, ¬(U a).active i x) → ∃ v ∈ t, v.active i x) ∧
      (∀ v ∈ t, ∀ a ∈ s, ∀ i x, v.active i x → ¬(U a).high i x) := by
  classical
  let i := u.target
  let B := ⋃ a ∈ s, {z | z ∈ (P i).coordinates.domain ∧ (U a).active i z}
  let K := u.support \ B
  have hk : IsCompact K :=
    u.compact.diff (isOpen_biUnion fun a _ => active_open R (U a) i)
  have h (z : K) : ∀ a ∈ s, ¬(U a).active i z.val := by
    intro a ha he
    exact z.property.2 (Set.mem_iUnion₂.mpr ⟨a, ha, u.inside z.property.1, he⟩)
  choose v hv hv' using fun z : K => avoid (R := R) U s hs (u.inside z.property.1) (h z)
  let A (z : K) := {y | y ∈ (P i).coordinates.domain ∧ (v z).active i y}
  have ha : K ⊆ ⋃ z, A z := fun y hy => Set.mem_iUnion.mpr
    ⟨⟨y, hy⟩, u.inside hy.1, hv ⟨y, hy⟩⟩
  obtain ⟨r, hr⟩ := hk.elim_finite_subcover A (fun z => active_open R (v z) i) ha
  refine ⟨r.image v, ?_, ?_⟩
  · intro j x hx he
    obtain ⟨y, hy, _, ⟨b⟩⟩ := u.active_iff.mp hx
    have hym : y ∈ K := by
      refine ⟨hy, ?_⟩
      intro h'
      obtain ⟨a, ha', _, hact⟩ := Set.mem_iUnion₂.mp h'
      exact he a ha' ((U a).active_transfer b hact)
    obtain ⟨z, hz, _, hz'⟩ := Set.mem_iUnion₂.mp (hr hym)
    exact ⟨v z, Finset.mem_image_of_mem _ hz, (v z).active_transfer b hz'⟩
  · intro w hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hw
    exact hv' z

end Cutoff

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
