import Papers.WP.Proof.External.Classical.ActualTrinionForgetfulMaps
import Papers.WP.Proof.External.Classical.ActualMarkedLogarithmicClasses

/-! Remove the low-dimensional relabellings and the entire first pushforward
from the geometric inputs to the partition criterion. -/

noncomputable section
set_option autoImplicit false

namespace WP.External.TopPairing

open WP.AlgebraicGeometry WP.Analysis.DifferentialPolynomials
open WP.AlgebraicGeometry.MarkedCurves WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
open WP.Geometry.ProjectiveRealCohomology WP.Geometry.ProjectiveCohomologyComputation

variable (D : ∀ g n, DMClasses.{0} g n)
    (htri : D 0 3 = actualTrinionPointClasses)
    (hc : ∀ i, (D 0 4).kappa₁ = (D 0 4).psi i)

/-- Only the cotangent action in dimension at least two needs to be supplied.
In particular the singleton relabelling on an elliptic curve is automatic. -/
theorem cotangentRelabelling_of_higher
    (hr : ∀ g n, Stable g n → 2 ≤ dimension g n → ∀ σ : Equiv.Perm (Fin n),
      ∃ f : (D g n).Carrier →+* (D g n).Carrier,
        (∀ a, (D g n).integral (f a) = (D g n).integral a) ∧
        ∀ i, f ((D g n).psi i) = (D g n).psi (σ i))
    (htri : D 0 3 = actualTrinionPointClasses)
    (hc : ∀ i, (D 0 4).kappa₁ = (D 0 4).psi i) : CotangentRelabelling D := by
  intro g n hs σ
  by_cases h : 2 ≤ dimension g n
  · exact hr g n hs h σ
  refine ⟨RingHom.id _, fun _ => rfl, ?_⟩
  intro i
  change (D g n).psi i = (D g n).psi (σ i)
  unfold Stable at hs
  unfold dimension at h
  have ht : (g = 0 ∧ n = 3) ∨ (g = 0 ∧ n = 4) ∨ n = 1 := by omega
  rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
  · rw [htri]
    rfl
  · exact (hc i).symm.trans (hc _)
  · exact congrArg (D g 1).psi (Subsingleton.elim _ _)

include htri hc in
/-- The only stable target with dimension zero is supplied by the actual
trinion. Positive-dimensional targets retain all geometric identities. -/
theorem forgetfulPushforwardData_of_positive
    (hI : (D 0 4).integral (D 0 4).kappa₁ = 1)
    (hsq : (D 0 4).kappa₁ ^ 2 = 0)
    (hf : ∀ g n, Stable g n → 0 < dimension g n → ForgetfulAt (D g n) (D g (n + 1))) :
    ForgetfulPushforwardData D := by
  intro g n hs
  change ForgetfulAt (D g n) (D g (n + 1))
  by_cases h : 0 < dimension g n
  · exact hf g n hs h
  unfold Stable at hs
  unfold dimension at h
  obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
  rw [htri]
  exact trinion_forgetfulAt (D 0 4) hc hI hsq

include htri hc in
/-- In the marked orbifold pairing it suffices to compare the cotangent
and the functional. The degree 1/24 is then a conclusion. -/
theorem partitionCriterion_of_higher_maps
    (e : (D 1 1).Carrier ≃ₐ[ℝ] RealProjectiveCohomology)
    (he : e ((D 1 1).psi 0) = markedShortCotangentClass)
    (hI : ∀ a, (D 1 1).integral a = complexStableOnePointOrbifoldPairing (e a))
    (hdeg : (D 0 4).integral (D 0 4).kappa₁ = 1)
    (hsq : (D 0 4).kappa₁ ^ 2 = 0)
    (hr : ∀ g n, Stable g n → 2 ≤ dimension g n → ∀ σ : Equiv.Perm (Fin n),
      ∃ f : (D g n).Carrier →+* (D g n).Carrier,
        (∀ a, (D g n).integral (f a) = (D g n).integral a) ∧
        ∀ i, f ((D g n).psi i) = (D g n).psi (σ i))
    (hf : ∀ g n, Stable g n → 0 < dimension g n → ForgetfulAt (D g n) (D g (n + 1))) :
    GeometricPartitionDVV D ↔
      ∃ J : IntersectionRealization.{0} topologicalPsiTheory, J.classes = D := by
  have ht := geometricPsi_of_orbifold_pairing D e he hI
  rw [geometricPsi_torus] at ht
  exact geometricPartitionDVV_iff_tauRealization D htri ht
    (cotangentRelabelling_of_higher D hr htri hc)
    (forgetfulPushforwardData_of_positive D htri hc hdeg hsq hf)

end WP.External.TopPairing
