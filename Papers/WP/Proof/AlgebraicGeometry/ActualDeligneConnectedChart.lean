import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Polynomial.IsIntegral
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneConnectedNormal
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexEtaleCoordinateChart

/-! Connected affine neighbourhoods of points of an étale chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open ComplexEtale
local notation:max "pt " R:max => Spec (CommRingCat.of R)
namespace Normal
private theorem component_open {X : Type} [TopologicalSpace X] [NoetherianSpace X]
    (x : X) : IsClopen (connectedComponent x) := by
  refine ⟨isClosed_connectedComponent, isClosed_compl_iff.mp ?_⟩
  let S := {a ∈ irreducibleComponents X | a ⊆ (connectedComponent x)ᶜ}
  have hs : S.Finite := NoetherianSpace.finite_irreducibleComponents.subset fun _ h => h.1
  have h : (connectedComponent x)ᶜ = ⋃ a ∈ S, a := by
    refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun _ h => h.2)
    intro y hy
    refine Set.mem_iUnion₂.mpr ⟨irreducibleComponent y, ⟨
      irreducibleComponent_mem_irreducibleComponents y,?_⟩,mem_irreducibleComponent⟩
    intro z hz hz'
    have h' := (irreducibleComponent_mem_irreducibleComponents y).1.isConnected
    have ht := h'.subset_connectedComponent hz (mem_irreducibleComponent (x := y))
    rw [← connectedComponent_eq hz'] at ht
    exact hy ht
  rw [h]
  exact hs.isClosed_biUnion fun _ hp => isClosed_of_mem_irreducibleComponents _ hp.1

variable {d : ℕ} {B : Type} [CommRing B]

theorem connected_away [NoetherianSpace (PrimeSpectrum B)] (x : PrimeSpectrum B) :
    ∃ b : B, x ∈ PrimeSpectrum.basicOpen b ∧
      PreconnectedSpace (PrimeSpectrum (Localization.Away b)) := by
  obtain ⟨b,_,hb⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen (component_open x)
  refine ⟨b, ?hp, preconnectedSpace_iff_univ.mpr ?_⟩
  case hp =>
    change x ∈ (PrimeSpectrum.basicOpen b : Set _)
    rw [← hb]; exact mem_connectedComponent
  let i := Spec.algebraMap B (Localization.Away b)
  apply i.isOpenEmbedding.isInducing.isPreconnected_image.mp
  rw [Set.image_univ]
  change _root_.IsPreconnected
    (Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away b))))
  rw [PrimeSpectrum.localization_away_comap_range _ b,← hb]
  exact isPreconnected_connectedComponent

set_option maxHeartbeats 900000 in
-- Identify the polynomial-coordinate algebra of the chart.
theorem affine_normal (p : pt B ⟶ Space d) [Etale p]
    [Nontrivial B] [PreconnectedSpace (PrimeSpectrum B)] :
    IsDomain B ∧ IsIntegrallyClosed B := by
  let _ : Algebra (MvPolynomial (Fin d) ℂ) B := (Spec.preimage p).hom.toAlgebra
  let _ : Algebra.Etale (MvPolynomial (Fin d) ℂ) B := by
    apply (HasRingHomProperty.Spec_iff (P := @Etale) (φ := Spec.preimage p)).mp
    rw [Spec.map_preimage]
    infer_instance
  let _ : IsIntegrallyClosed (MvPolynomial (Fin d) ℂ) :=
    UniqueFactorizationMonoid.instIsIntegrallyClosed
  exact etale_normal (MvPolynomial (Fin d) ℂ) B

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
