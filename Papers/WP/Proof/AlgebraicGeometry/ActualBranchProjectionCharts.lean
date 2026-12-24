import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionWindow

/-! The two affine-line windows cover the complement of the actual double point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {T : Scheme.{0}}
    {p : T ⟶ Spec (CommRingCat.of R)} {x : T}

theorem window_on_chart {U Y : Scheme.{0}} (j : U ⟶ T) (v : U ⟶ Y)
    (g : Y ⟶ Spec (CommRingCat.of R)) (u : Spec (CommRingCat.of A) ⟶ Y)
    [IsOpenImmersion j] [IsOpenImmersion v] [IsOpenImmersion u]
    (hb : j ≫ p = v ≫ g) (hg : u ≫ g = Spec.algebraMap R A)
    (z : U) (hz : j z = x) (a : Spec (CommRingCat.of A)) (ha : v z = u a) :
    ∃ W : Window p x A, W.centre = a := by
  obtain ⟨t, ht, ht'⟩ := Scheme.exists_preimage_of_isPullback
    (.of_hasPullback v u) z a ha
  let W : Window p x A := {
    src := pullback v u
    inc := pullback.fst _ _ ≫ j
    coord := pullback.snd _ _
    inc_open := inferInstance
    coord_open := inferInstance
    point := t
    atPoint := by rw [Scheme.Hom.comp_apply, ht, hz]
    base := by rw [Category.assoc, hb, ← Category.assoc, pullback.condition,
      Category.assoc, hg] }
  exact ⟨W, ht'⟩

variable [Algebra ℂ R]

theorem window_cases (hc : Charts p) (x : T) :
    Nonempty (Window p x R[X]) ∨
      ∃ (d : R) (W : Window p x (NodeRing R d)), d ≠ 0 ∧
        nodeX d ∈ W.centre.asIdeal ∧ nodeY d ∈ W.centre.asIdeal := by
  obtain ⟨U, j, z, δ, v, hx, hδ, hj, hv, hb⟩ := hc x
  let ρ := parameter δ
  by_cases h : ∃ b, v z ∈ BaseChange.infinityOpen ℂ R ρ b
  · obtain ⟨b, hy⟩ := h
    rw [← BaseChange.polynomialChart_range] at hy
    obtain ⟨a, ha⟩ := hy
    obtain ⟨W, _⟩ := window_on_chart j v (ground δ) (BaseChange.polynomialChart ℂ R ρ b)
      hb (BaseChange.polynomialChart_ground _ _ _ _) z hx a ha.symm
    exact Or.inl ⟨W⟩
  right
  have hz : v z ∈ BaseChange.chartOpen ℂ R ρ 2 := by
    have hy : v z ∈ ⨆ i, BaseChange.chartOpen ℂ R ρ i := by
      rw [BaseChange.chartOpens_cover]; exact Set.mem_univ _
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    fin_cases i
    · exact False.elim (h ⟨false, hi⟩)
    · exact False.elim (h ⟨true, hi⟩)
    · exact hi
  rw [← BaseChange.quotientChart_range] at hz
  obtain ⟨a, ha⟩ := hz
  obtain ⟨W, hw⟩ := window_on_chart j v (ground δ) (BaseChange.quotientChart ℂ R ρ)
    hb (BaseChange.quotientChart_ground _ _ _) z hx a ha.symm
  let d := BaseChange.scalarValue ℂ R ρ
  have hd : d ≠ 0 := by
    change eval₂ (algebraMap ℂ R) δ X ≠ 0
    rwa [eval₂_X]
  refine ⟨d, W, hd, ?_, ?_⟩
  · rw [hw]
    by_contra hn
    have ht : a ∈ BaseChange.quotientChart ℂ R ρ ⁻¹ᵁ BaseChange.chartOpen ℂ R ρ 0 := by
      rw [BaseChange.quotientChart_preimage_standard]
      exact hn
    exact h ⟨false, ha ▸ (show BaseChange.quotientChart ℂ R ρ a ∈
      BaseChange.infinityOpen ℂ R ρ false from ht)⟩
  · rw [hw]
    by_contra hn
    have ht : a ∈ BaseChange.quotientChart ℂ R ρ ⁻¹ᵁ BaseChange.chartOpen ℂ R ρ 1 := by
      rw [BaseChange.quotientChart_preimage_standard]
      exact hn
    exact h ⟨true, ha ▸ (show BaseChange.quotientChart ℂ R ρ a ∈
      BaseChange.infinityOpen ℂ R ρ true from ht)⟩

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
