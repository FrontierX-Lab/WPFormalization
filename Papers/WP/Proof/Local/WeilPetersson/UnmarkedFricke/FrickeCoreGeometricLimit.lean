import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeCofiniteGeometricLimit
import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.FrickeMovingCoreExterior
import Papers.WP.Proof.Geometry.ActualCoreDoubleSeam.Chamber

/-! A geometric limit preserves the same original marked core. Its finite
physical area then rules out extra limit transformations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.CoreCover WP.V5.Local.CosetUnfolding
open WP.V5.Spectral.QuotientConjugacyProof

section

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
variable {X : Type*} [TopologicalSpace X] {L : X → Fin n → ℝ}
variable (r : ∀ x, MarkedRepresentation P (L x)) (hr : Continuous (fun x => (r x).val))
variable (hL : Continuous L) {I : Type*} (l : Filter I) [l.NeBot]
variable (x : I → X) (x₀ : X) (hx : Tendsto x l (𝓝 x₀))

include hr hx hL in
/-- Every actual geometric limit transformation carries the original
limiting physical Fricke core into itself. -/
theorem actual_fricke_family_limit_smul_core (g : PSL2) (hg : g ∈ frickeFamilyGeometricLimitSubgroup l (fun i => (r (x i)).val))
    {z : ℍ} (hz : z ∈ coreDomain (r x₀).val.hom.range) : g • z ∈ coreDomain (r x₀).val.hom.range := by
  let C := coreDomain (r x₀).val.hom.range
  obtain ⟨w,hw⟩ := hg
  obtain ⟨o,ho⟩ := (r x₀).property.core_interior_nonempty
  have hInt : interior C ⊆ (g • ·) ⁻¹' C := by
    intro y hy
    let u (i : I) := (r (x i)).val.hom (w i) • y
    have hu : Tendsto u l (𝓝 (g • y)) := hw.smul tendsto_const_nhds
    have hxo : Tendsto (fun i => (x i,y)) l (𝓝 (x₀,y)) := hx.prodMk_nhds tendsto_const_nhds
    have hxi : ∀ᶠ i in l, y ∈ interior (coreDomain (r (x i)).val.hom.range) :=
      hxo.eventually (actual_fricke_core_interior_moving
        (fun p => (r p).val) hr.continuousAt hy)
    have hIn : ∀ᶠ i in l, u i ∈ coreDomain (r (x i)).val.hom.range := hxi.mono fun i hi =>
      coreDomain_deck_invariant (markedImage (r (x i))) ⟨(r (x i)).val.hom (w i),⟨w i,rfl⟩⟩ y
        (interior_subset hi)
    by_contra hOut
    have hOutside := actual_fricke_core_exterior_moving
      L r hr.continuousAt
      (fun j hj => ((continuous_apply j).comp hL).continuousAt.eventually (lt_mem_nhds hj)) hOut
    have hEv := (hx.prodMk_nhds hu).eventually hOutside
    obtain ⟨i,hi₁,hi₂⟩ := (hIn.and hEv).exists
    exact hi₂ hi₁
  have hClosed : IsClosed ((g • ·) ⁻¹' C) := (coreDomain_closed _).preimage (continuous_const_smul g)
  have hCore := WP.V5.Stage1.CoreDoubleSeam.closure_interior_domain C
    (coreDomain_closed _) (coreDomain_convex _) o ho
  apply closure_minimal hInt hClosed
  exact hCore.symm ▸ hz

include hr hx hL in
/-- At every actual fixed-length mixed Fricke point, the exact geometric
limit consists of the original limiting deck words. -/
theorem fricke_family_geometric_limit_eq_actual_range :
    frickeFamilyGeometricLimitSubgroup l (fun i => (r (x i)).val) = (r x₀).val.hom.range := by
  apply fricke_family_geometric_limit_eq_actual_range_of_positive_power r hr l x x₀ hx
  intro g hg
  let G := frickeFamilyGeometricLimitSurface r hr l x x₀ hx
  let H := (r x₀).val.hom.range.comap (Deck G).subtype
  let C := coreDomain (r x₀).val.hom.range
  have hCompat : (r x₀).val.hom.range ≤ Deck G := fricke_family_range_le_geometric_limit r hr l x x₀ hx
  have hDeck : Deck (subgroupSurface G H) = Deck (markedImage (r x₀)) := by
    change H.map (Deck G).subtype = (r x₀).val.hom.range
    ext u
    constructor
    · rintro ⟨⟨a,ha⟩,h,rfl⟩
      exact h
    · intro h
      exact ⟨⟨u,hCompat h⟩,h,rfl⟩
  have hSame := actual_surfaceGroup_eq_of_literal_deck_eq _ _ hDeck
  have hFinite : volume (C ∩ dirichletDomain (subgroupSurface G H)) ≠ ⊤ := by
    rw [hSame]
    change volume (coreDomain (Deck (markedImage (r x₀))) ∩ dirichletDomain (markedImage (r x₀))) ≠ ⊤
    rw [actual_core_dirichlet_volume (markedImage (r x₀))]
    exact (r x₀).property.core_finite
  have hPos : (volume : Measure ℍ) C ≠ 0 := by
    have hI := isOpen_interior.measure_pos (volume : Measure ℍ) (r x₀).property.core_interior_nonempty
    exact (lt_of_lt_of_le hI (measure_mono interior_subset)).ne'
  have hInv (a : Deck G) (y : ℍ) : a • y ∈ C ↔ y ∈ C := by
    constructor
    · intro hy
      have he := actual_fricke_family_limit_smul_core r hr hL l x x₀ hx
        (a⁻¹ : Deck G).val (a⁻¹ : Deck G).property hy
      change (a : PSL2)⁻¹ • ((a : PSL2) • y) ∈ C at he
      rwa [inv_smul_smul] at he
    · exact actual_fricke_family_limit_smul_core r hr hL l x x₀ hx a.val a.property
  let : H.FiniteIndex := finiteIndex_of_finite_invariant_region G H C
    (coreDomain_closed _).measurableSet hPos hInv hFinite
  have hIndex : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨k,hk,_,hkh⟩ := H.exists_pow_mem_of_index_ne_zero hIndex (⟨g,hg⟩ : Deck G)
  exact ⟨k,hk,hkh⟩

end

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
variable {I : Type*} (l : Filter I) [l.NeBot] (ρ : I → MarkedRepresentation P L)
variable (ρ₀ : MarkedRepresentation P L) (hρ : Tendsto ρ l (𝓝 ρ₀))

include hρ in
/-- Every actual geometric limit transformation carries the original
limiting physical Fricke core into itself. -/
theorem actual_fricke_limit_smul_core (g : PSL2) (hg : g ∈ frickeGeometricLimitSubgroup l ρ)
    {z : ℍ} (hz : z ∈ coreDomain ρ₀.val.hom.range) : g • z ∈ coreDomain ρ₀.val.hom.range :=
  actual_fricke_family_limit_smul_core (L := fun _ : MarkedRepresentation P L => L)
    id continuous_subtype_val continuous_const l ρ ρ₀ hρ g hg hz

include hρ in
/-- At every actual fixed-length mixed Fricke point, the exact geometric
limit consists of the original limiting deck words. -/
theorem fricke_geometric_limit_eq_actual_range :
    frickeGeometricLimitSubgroup l ρ = ρ₀.val.hom.range :=
  fricke_family_geometric_limit_eq_actual_range (L := fun _ : MarkedRepresentation P L => L)
    id continuous_subtype_val continuous_const l ρ ρ₀ hρ

end WP.V5.Local.BorderedSource
