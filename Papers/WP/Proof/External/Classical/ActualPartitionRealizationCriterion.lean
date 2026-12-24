import Papers.WP.Proof.External.Classical.ActualCommonForgetfulPushforward
import Papers.WP.Proof.External.Classical.ActualSignedCotangentRelabelling
import Papers.WP.Proof.External.Classical.ActualLowDegreeKappaProjection

/-! A criterion for realizing the constructed numerical solution by the
very same geometric classes, including the mixed transformation. -/

noncomputable section
set_option autoImplicit false

universe u
namespace WP.External.TopPairing
open WP.Analysis.DifferentialPolynomials

/-- The original identification of pure monomials uniquely determines the
signed pairing, including the unstable, negative and off-degree cases. -/
theorem geometricPsi_eq_of_realization {P : PsiTheory} (J : IntersectionRealization.{u} P) :
    geometricPsi J.classes = P.psi := by
  funext g d
  by_cases hv : ¬ Stable g d.length ∨ (∃ k ∈ d, k < 0) ∨
      d.sum ≠ 3 * (g : ℤ) - 3 + d.length
  · rw [geometricPsi_vanish_of_pairing J.classes g d hv, P.vanish g d hv]
  push Not at hv
  obtain ⟨hs, hn, hdim⟩ := hv
  let a := d.map Int.toNat
  have hm : a.map Int.ofNat = d := map_ofNat_toNat d hn
  have hlen : a.length = d.length := List.length_map Int.toNat
  let e : Fin a.length → ℕ := fun i => a[i]
  have he : List.ofFn e = a := List.ofFn_getElem
  have htop : ∑ i, e i = dimension g a.length := by
    rw [← List.sum_ofFn, he, hlen]
    apply Int.ofNat_injective
    change (a.sum : ℤ) = (dimension g d.length : ℤ)
    rw [← sum_map_int, hm, dimension_cast_of_stable g d.length hs, hdim]
  have h := J.pure_identification g a.length e (hlen.symm ▸ hs) htop
  rw [pure, he, hm] at h
  rw [geometricPsi, ite_eq_left ⟨hs, hn⟩]
  exact h

/-- Realization forces the sorted pivot equations without any additional
data on the projection or on the action of permutations. -/
theorem partitionDVV_of_realization {P : PsiTheory} (J : IntersectionRealization.{u} P) :
    GeometricPartitionDVV J.classes := by
  intro g pivot d hg hp hsort _ _
  rw [geometricPsi_eq_of_realization J]
  apply P.dvv
  · intro k hk
    exact (Int.natCast_nonneg pivot).trans ((List.pairwise_cons.mp hsort).1 k hk)
  · unfold complexity
    omega

variable (D : ∀ g n, DMClasses.{0} g n)
    (htri : D 0 3 = WP.AlgebraicGeometry.actualTrinionPointClasses)
    (htor : (D 1 1).integral ((D 1 1).psi 0) = 1 / 24)
    (hr : CotangentRelabelling D) (hf : ForgetfulPushforwardData D)

include htri htor hr hf in
/-- Given the two geometric base pairings, relabellings and one-mark pushforwards,
the restricted set of partition equations is necessary and sufficient for a
realization of the constructed tau solution on precisely the given class family. -/
theorem geometricPartitionDVV_iff_tauRealization :
    GeometricPartitionDVV D ↔
      ∃ J : IntersectionRealization.{0} topologicalPsiTheory, J.classes = D := by
  constructor
  · intro h
    have H := forgetfulSectionData_of_pushforward D hf
    exact ⟨tauRealizationOfPartitions D (geometricPsi_of_actualTrinion D htri)
      ((geometricPsi_torus D).trans htor) (geometricPsi_symmetry D hr)
      (geometricPsi_string D H) (geometricPsi_dilaton D H) h
      (kappaProjection_of_pushforward D hf), rfl⟩
  · rintro ⟨J, hJ⟩
    rw [← hJ]
    exact partitionDVV_of_realization J

end WP.External.TopPairing
