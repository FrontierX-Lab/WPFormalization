import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealCohomology

/-! Extracting finitely many original charts from a finite bound on the pencil. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

open ComplexEtale WP.Geometry.Cohomology
variable (hr : 2 < 2 * g + n)

open PencilGrad PencilSlice

theorem finite_of_bound {R : ℕ}
    (h : ∀ D : StableMarkedCurveFamily K g n, ∃ m : ℕ, m ≤ R ∧
      Nonempty (MarkedChartSpan (𝟙 K) (models hr m).ground D (models hr m).family K)) :
    ∃ (J : Type) (a : J → Charts hr), Finite J ∧
      ∀ {T : Scheme.{0}} (q : T ⟶ K) (D : StableMarkedCurveFamily T g n),
        AtlasAt (fun j => families hr (a j)) q D := by
  classical
  let _ : ∀ i, Smooth (families hr i).ground :=
    (PencilSlice.countable_atlas hr).choose_spec.choose_spec.2.2.1
  let W := fun i : Fin (R+1) => models hr i.val
  have hw : CoversComplexCurves W := by
    intro D
    obtain ⟨m,hm,e⟩ := h D
    exact ⟨⟨m,Nat.lt_succ_of_le hm⟩, K, e, ⟨IsLocalRing.closedPoint ℂ⟩⟩
  let _ : ∀ i, LocallyOfFiniteType (W i).ground := fun i => model_type hr _
  let _ : ∀ i, CompactSpace ↥(W i).base := fun i => compact_models hr _
  choose s hs using fun i => finite_selection (Y := families hr) (covers hr)
    (W i).ground (W i).family
  let J := Σ i, ↥(s i)
  let a : J → Charts hr := fun j => j.2.1
  let Z := fun j : J => families hr (a j)
  let _ : ∀ j, LocallyOfFinitePresentation (Z j).ground := fun j =>
    inferInstanceAs (LocallyOfFinitePresentation (families hr (a j)).ground)
  refine ⟨J, a, inferInstance, (atlas_iff_complex_and_etale (Y := Z) hr).mpr ⟨?_, ?_⟩⟩
  · intro D
    obtain ⟨i, L, hL⟩ := complex_point hr hw D
    have hl : L.left = 𝟙 _ := (Category.comp_id _).symm.trans (L.comm.trans hL)
    have b := L.onCartesianFamilies
    rw [hl] at b
    have ht := hs i a fun j hj => ⟨⟨i,j,hj⟩, rfl⟩
    have t := ht.pull L.right hr
    rw [hL] at t
    obtain ⟨P, C, _, _, hc⟩ := t.transport (inv b ≫ (cartesianStableFamilyIdentity.app D).hom)
    obtain ⟨j, x, _⟩ := hc (IsLocalRing.closedPoint ℂ)
    exact ⟨j, P j, ⟨C j⟩, ⟨x⟩⟩
  · intro B _ _ _ D i V C hC
    exact ((atlas_iff_complex_and_etale (Y := families hr) hr).mp (covers hr)).2 B D (a i) C hC


end WP.AlgebraicGeometry.MarkedCurves.StableReal
