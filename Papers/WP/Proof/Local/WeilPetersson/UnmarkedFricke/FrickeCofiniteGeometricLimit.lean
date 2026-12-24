import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeGeometricLimitGroup
import Papers.WP.Proof.Local.CosetUnfolding.PhysicalCovolume

/-! A lattice Fricke limit is also the full geometric limit of its original
deck words. The actual covering degree and unique roots exclude any extra
limit element. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.CosetUnfolding WP.V5.RootedHolonomy.PositiveFrame

theorem actual_surfaceGroup_eq_of_literal_deck_eq (X Y : SurfaceGroup)
    (h : Deck X = Deck Y) : X = Y := by
  rcases X with ⟨⟨⟨X,hX⟩⟩,hXF⟩
  rcases Y with ⟨⟨⟨Y,hY⟩⟩,hYF⟩
  change X = Y at h
  subst Y
  rfl

/-- The original effective deck group has unique positive integral roots. -/
theorem actual_deck_pow_injective_of_pos (R : SurfaceGroup) (k : ℕ) (hk : 0 < k) :
    Function.Injective (fun a : Deck R => a ^ k) := by
  let Γ := Deck R
  let : DiscreteTopology Γ := R.property.1
  let : IsCancelSMul Γ ℍ := WP.V5.Stage1.CoherentLift.native_free_of_torsionFree Γ R.property.2
  intro a b h
  by_cases ha : a ^ k = 1
  · exact (R.property.2 a k hk ha).trans (R.property.2 b k hk (h.symm.trans ha)).symm
  have ha' : ((a ^ k : Γ) : PSL2) ≠ 1 := fun h => ha (Subtype.ext h)
  obtain ⟨d,_,hInf,hCent⟩ := exists_cyclic_centralizer Γ ((a^k : Γ) : PSL2) (a^k).property ha'
  have haC : Commute ((a ^ k : Γ) : PSL2) (a : PSL2) := (Commute.refl (a : PSL2)).pow_left k
  have hbC : Commute ((a ^ k : Γ) : PSL2) (b : PSL2) := by
    rw [show ((a^k : Γ) : PSL2) = (b : PSL2)^k from congrArg Subtype.val h]
    exact (Commute.refl (b : PSL2)).pow_left k
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp ((hCent a.val a.property).mp haC)
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp ((hCent b.val b.property).mp hbC)
  have hPow : (d ^ m) ^ k = (d ^ n) ^ k := by
    rw [hm,hn]
    exact congrArg (fun x : Γ => x.val) h
  have hMul : m * (k : ℤ) = n * (k : ℤ) :=
    (injective_zpow_iff_not_isOfFinOrder.mpr hInf)
      (by simpa only [zpow_mul,zpow_natCast] using hPow)
  have hk' : (k : ℤ) ≠ 0 := by exact_mod_cast hk.ne'
  have hmn := congrArg (fun j : ℤ => d ^ j) (mul_right_cancel₀ hk' hMul)
  exact Subtype.ext (hm.symm.trans (hmn.trans hn))

private theorem cofinite_range_positive_power_of_geometric_limit
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    {I : Type*} (l : Filter I) [l.NeBot] (ρ : I → MarkedRepresentation P L)
    (ρ₀ : MarkedRepresentation P L) (hρ : Tendsto ρ l (𝓝 ρ₀))
    (hArea : area (markedImage ρ₀) univ ≠ ⊤)
    (g : PSL2) (hg : g ∈ frickeGeometricLimitSubgroup l ρ) :
    ∃ k : ℕ, 0 < k ∧ g ^ k ∈ ρ₀.val.hom.range := by
  let G := frickeGeometricLimitSurface l ρ ρ₀ hρ
  have hCompat : ρ₀.val.hom.range ≤ Deck G := fricke_range_le_geometric_limit l ρ ρ₀ hρ
  let H := ρ₀.val.hom.range.comap (Deck G).subtype
  have hDeck : Deck (subgroupSurface G H) = Deck (markedImage ρ₀) := by
    change H.map (Deck G).subtype = ρ₀.val.hom.range
    ext z
    constructor
    · rintro ⟨⟨a,ha⟩,h,rfl⟩
      exact h
    · intro h
      exact ⟨⟨z,hCompat h⟩,h,rfl⟩
  have hSame := actual_surfaceGroup_eq_of_literal_deck_eq _ _ hDeck
  have hFinite : area (subgroupSurface G H) univ ≠ ⊤ := hSame.symm ▸ hArea
  let : H.FiniteIndex := finiteIndex_of_finite_area G H hFinite
  have hIndex : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨k,hk,_,hkh⟩ := H.exists_pow_mem_of_index_ne_zero hIndex (⟨g,hg⟩ : Deck G)
  exact ⟨k,hk,hkh⟩

/-- A positive power in the original limiting range identifies a geometric
limit word in any continuous actual Fricke family. -/
theorem fricke_family_geometric_limit_eq_actual_range_of_positive_power
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
    {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ} (r : ∀ x, MarkedRepresentation P (L x))
    (hr : Continuous (fun x => (r x).val)) {I : Type*} (l : Filter I) [l.NeBot]
    (x : I → X) (x₀ : X) (hx : Tendsto x l (𝓝 x₀))
    (hPower : ∀ g ∈ frickeFamilyGeometricLimitSubgroup l (fun i => (r (x i)).val),
      ∃ k : ℕ, 0 < k ∧ g ^ k ∈ (r x₀).val.hom.range) :
    frickeFamilyGeometricLimitSubgroup l (fun i => (r (x i)).val) = (r x₀).val.hom.range := by
  apply le_antisymm _ (fricke_family_range_le_geometric_limit r hr l x x₀ hx)
  intro g hg
  obtain ⟨k,hk,⟨w₀,hw₀⟩⟩ := hPower g hg
  obtain ⟨w,hw⟩ := hg
  have hp : Tendsto (fun i => (r (x i)).val.hom (w i ^ k)) l (𝓝 ((r x₀).val.hom w₀)) := by
    simpa only [map_pow,hw₀] using hw.pow k
  have he := eventually_fricke_family_word_eq_of_convergent_value
    r hr x₀ x (fun i => w i ^ k) w₀ hx hp
  obtain ⟨i,hi⟩ := he.exists
  have hWord : ∀ᶠ j in l, w j = w i :=
    he.mono fun j hj => (actual_deck_pow_injective_of_pos R.val k hk) (hj.trans hi.symm)
  have hC : Continuous (fun y : X => (r y).val.hom (w i)) :=
    (continuous_representation_evaluation R (w i)).comp hr
  have hRestrict : Tendsto (fun j => (r (x j)).val.hom (w i)) l (𝓝 g) :=
    hw.congr' (hWord.mono fun j hj => by
      change (r (x j)).val.hom (w j) = (r (x j)).val.hom (w i)
      rw [hj])
  exact ⟨w i,tendsto_nhds_unique (hC.continuousAt.tendsto.comp hx) hRestrict⟩

/-- A positive power in the original limiting deck group suffices to
identify a geometric limit word. The original word group has unique roots. -/
theorem fricke_geometric_limit_eq_actual_range_of_positive_power
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    {I : Type*} (l : Filter I) [l.NeBot] (ρ : I → MarkedRepresentation P L)
    (ρ₀ : MarkedRepresentation P L) (hρ : Tendsto ρ l (𝓝 ρ₀))
    (hPower : ∀ g ∈ frickeGeometricLimitSubgroup l ρ,
      ∃ k : ℕ, 0 < k ∧ g ^ k ∈ ρ₀.val.hom.range) :
    frickeGeometricLimitSubgroup l ρ = ρ₀.val.hom.range :=
  fricke_family_geometric_limit_eq_actual_range_of_positive_power
    (L := fun _ : MarkedRepresentation P L => L) id continuous_subtype_val l ρ ρ₀ hρ hPower

/-- In the cofinite case every geometric limit element is an original
limiting deck word, and evaluation supplies all those words. -/
theorem fricke_geometric_limit_eq_actual_cofinite_range
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    {I : Type*} (l : Filter I) [l.NeBot] (ρ : I → MarkedRepresentation P L)
    (ρ₀ : MarkedRepresentation P L) (hρ : Tendsto ρ l (𝓝 ρ₀))
    (hArea : area (markedImage ρ₀) univ ≠ ⊤) :
    frickeGeometricLimitSubgroup l ρ = ρ₀.val.hom.range :=
  fricke_geometric_limit_eq_actual_range_of_positive_power l ρ ρ₀ hρ
    (cofinite_range_positive_power_of_geometric_limit l ρ ρ₀ hρ hArea)

end WP.V5.Local.BorderedSource
