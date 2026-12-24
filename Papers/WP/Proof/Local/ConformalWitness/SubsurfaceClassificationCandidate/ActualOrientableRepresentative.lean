import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.ActualMobiusExclusion
import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.CanonicalCrosscap
import Papers.WP.Proof.Local.ConformalWitness.SubsurfaceClassificationCandidate.PhysicalPair
import Papers.WP.Proof.Geometry.ActualRelativeExteriorInjectivity.ActualCharts

/-! A subset of the original oriented hyperbolic quotient cannot have a
nonorientable stock representative. The model would supply an original
Möbius strip, forbidden by the cyclic-cover argument. -/

noncomputable section
set_option autoImplicit false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Manifold

namespace WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Stage1.CollarInjectivity
open WP.Topology.StandardOrientable LeanEval.Topology.ClassificationOfSurfaces

/-- The nonorientable canonical branch is impossible for the literal
subspace of any free discrete hyperbolic quotient. -/
theorem not_nonorientable_representative_of_actual_subspace
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (K : Set (OrbitSurface Γ)) {p b : ℕ} (hp : 1 ≤ p) :
    ¬ Nonempty (K ≃ₜ Quot (NonOrientableRel p b)) := by
  rintro ⟨e⟩
  obtain ⟨f, hfDeck, hfiber⟩ := exists_canonical_crosscap_strip p b hp
  let j : C(Quot (NonOrientableRel p b), OrbitSurface Γ) :=
    ⟨Subtype.val ∘ e.symm, continuous_subtype_val.comp e.symm.continuous⟩
  have hj : Injective j := Subtype.val_injective.comp e.symm.injective
  exact not_exists_actual_mobius_strip Γ
    ⟨j.comp f, fun x y => congrArg j (hfDeck x y), fun x y h => hfiber x y (hj h)⟩

/-- Any actual topological classification of the embedded subspace into
the three stock branches gives the exact orientable physical pair. -/
theorem actual_physical_pair_of_stock_representative
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (K : Set (OrbitSurface Γ)) [ChartedSpace (EuclideanHalfSpace 2) K]
    (h : Nonempty (K ≃ₜ SphereRepresentative) ∨
      ∃ p b, ((1 ≤ p ∨ 1 ≤ b) ∧ Nonempty (K ≃ₜ Quot (OrientableRel p b))) ∨
        (1 ≤ p ∧ Nonempty (K ≃ₜ Quot (NonOrientableRel p b)))) :
    ∃ g b : ℕ, Nonempty (PairModel K (ModelWithCorners.boundary (I := 𝓡∂ 2) K) g b) := by
  let : ChartedSpace (ℝ × ℝ) (OrbitSurface Γ) := orbitCharts Γ
  apply exists_actual_physical_pair_of_orientable_representative K
  rcases h with hs | ⟨p, b, h⟩
  · exact Or.inl hs
  · rcases h with ho | ⟨hp, hn⟩
    · exact Or.inr ⟨p, b, ho⟩
    · exact (not_nonorientable_representative_of_actual_subspace Γ K hp hn).elim

end WP.V5.Local.ConformalWitness.SubsurfaceClassificationCandidate
