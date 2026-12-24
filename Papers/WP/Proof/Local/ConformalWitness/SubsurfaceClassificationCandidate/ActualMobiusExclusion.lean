import Papers.WP.Proof.Geometry.ActualGeodesicNeighborhood.DeckCongruentEdgeLifts
import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.PlanarMobiusExclusion
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualCyclicExteriorCusp
import Mathlib.Topology.Homotopy.Lifting

/-! A hypothetical embedded open Möbius strip in the actual hyperbolic
quotient lifts to the cyclic cover determined by its center. The cyclic
cover lies in the plane, where the complementary-side obstruction applies. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Stage1.GeodesicNeighborhood
open WP.V5.Stage1.SupportRelativeCandidate

/-- A parametrized open Möbius strip with its actual deck fibers cannot
embed in a free discrete hyperbolic surface quotient. -/
theorem not_exists_actual_mobius_strip (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] : ¬ ∃ f : C(ℝ × ℝ, OrbitSurface Γ),
    (∀ x y, f (x + 1, -y) = f (x, y)) ∧
    (∀ p q, f p = f q → ∃ k : ℤ, p.1 = q.1 + k ∧ p.2 = (-1 : ℝ) ^ k * q.2) := by
  rintro ⟨f, hdeck, hfiber⟩
  obtain ⟨o, ho⟩ := OrbitSurface.projection_surjective Γ (f (0, 0))
  have hCover := OrbitSurface.projection_isCoveringMap Γ
  obtain ⟨F, ⟨_, hF⟩, _⟩ := hCover.existsUnique_continuousMap_lifts f (0, 0) o ho
  have hLift (p : ℝ × ℝ) : OrbitSurface.projection Γ (F p) = f p := congrFun hF p
  let T : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p => (p.1 + 1, -p.2), by fun_prop⟩
  obtain ⟨γ, hγ⟩ := actual_projected_lifts_deck_congruent F (F.comp T) (0, 0) (fun p => by
    change OrbitSurface.projection Γ (F p) = OrbitSurface.projection Γ (F (p.1 + 1, -p.2))
    rw [hLift, hLift, hdeck])
  apply not_exists_planar_mobius_strip
  by_cases hγ₁ : γ = 1
  · let G : C(ℝ × ℝ, ℂ) := ⟨fun p => (F p : ℂ), UpperHalfPlane.continuous_coe.comp F.continuous⟩
    refine ⟨G, fun x y => ?_, fun p q hpq => ?_⟩
    · have h : F (x, y) = F (x + 1, -y) := by simpa [hγ₁, T] using hγ (x, y)
      exact congrArg (fun z : ℍ => (z : ℂ)) h.symm
    · have heq : F p = F q := UpperHalfPlane.ext hpq
      exact hfiber p q ((hLift p).symm.trans ((congrArg _ heq).trans (hLift q)))
  · let H := Subgroup.zpowers (γ : SL(2, ℝ))
    let hH : H ≤ Γ := Subgroup.zpowers_le.mpr γ.property
    let δ : H := ⟨γ, Subgroup.mem_zpowers _⟩
    obtain ⟨E⟩ := exists_actual_nontrivial_cyclic_puncture Γ γ hγ₁
    let Q : C(ℝ × ℝ, OrbitSurface H) := ⟨OrbitSurface.projection H ∘ F,
      (OrbitSurface.continuous_projection H).comp F.continuous⟩
    let G : C(ℝ × ℝ, ℂ) := ⟨fun p => (E (Q p)).val,
      continuous_subtype_val.comp (E.continuous.comp Q.continuous)⟩
    refine ⟨G, fun x y => ?_, fun p q hpq => ?_⟩
    · have h : δ • F (x, y) = F (x + 1, -y) := hγ (x, y)
      have hQ : Q (x + 1, -y) = Q (x, y) := by
        change OrbitSurface.projection H (F (x + 1, -y)) = OrbitSurface.projection H (F (x, y))
        rw [← h, OrbitSurface.projection_smul]
      exact congrArg (fun z => (E z).val) hQ
    · have hQ : Q p = Q q := E.injective (Subtype.ext hpq)
      have h := congrArg (SubgroupLoops.inclusion H Γ hH) hQ
      change OrbitSurface.projection Γ (F p) = OrbitSurface.projection Γ (F q) at h
      exact hfiber p q ((hLift p).symm.trans (h.trans (hLift q)))

end WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate
