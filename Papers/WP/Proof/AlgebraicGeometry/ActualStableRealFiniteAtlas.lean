import Papers.WP.Proof.AlgebraicGeometry.ActualBoundedStableParameterSpan
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealSubatlas
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedOrbitLimit

/-! Finite affine subatlas for all stable types and the corresponding orbit cover. -/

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

theorem finite_atlas :
    ∃ (J : Type) (a : J → Charts hr), Finite J ∧
      ∀ {T : Scheme.{0}} (q : T ⟶ K) (D : StableMarkedCurveFamily T g n),
        AtlasAt (fun j => families hr (a j)) q D :=
  finite_of_bound hr (bounded_model_span hr)

theorem finite_orbit_cover {d : ℕ} (P : Pieces (families hr) d) :
    ∃ (J : Type) (a : J → Charts hr), Finite J ∧
      ∀ x : P.Orbits, ∃ j s, P.ofAffine (a j) s = x := by
  let _ : ∀ i, Smooth (families hr i).ground :=
    (PencilSlice.countable_atlas hr).choose_spec.choose_spec.2.2.1
  obtain ⟨J,a,hJ,hZ⟩ := finite_atlas hr
  let Z := fun j => families hr (a j)
  let _ : ∀ j, LocallyOfFinitePresentation (Z j).ground := fun j =>
    inferInstanceAs (LocallyOfFinitePresentation (families hr (a j)).ground)
  refine ⟨J,a,hJ,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := P.orbit_surjective x
  have hc := ((atlas_iff_complex_and_etale (Y := Z) hr).mp hZ).1
  obtain ⟨j, L, hL⟩ := complex_point hr hc (P.objectCurve y)
  have hl : L.left = 𝟙 _ := (Category.comp_id _).symm.trans (L.comm.trans hL)
  have b := L.onCartesianFamilies
  rw [hl] at b
  exact ⟨j, ⟨L.right,hL⟩, (P.ofAffine_eq _ _ _).mpr
    ⟨inv b ≫ (cartesianStableFamilyIdentity.app _).hom⟩⟩


end WP.AlgebraicGeometry.MarkedCurves.StableReal
