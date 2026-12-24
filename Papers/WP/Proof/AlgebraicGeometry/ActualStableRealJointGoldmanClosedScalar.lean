import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedNormalize

/-! A proper deck action on the plane admits a smooth primitive for affine jumps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


open WP WP.External WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
  WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CoreMarking WP.V5.Local.CoreCover WP.V5.Local.CuspLabels
open WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups

open WP.V5.ActualCutFibre WP.V5.ReindexedCut WP.External.HyperbolicPacking
open FiniteCut.GlobalFactory WP.V5.Local.Statements WP.V5.Local.BorderedSource

open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open scoped Pointwise

namespace Shore
open Metric Function
namespace Weighted

variable {G : Type} [Group G] {D : Set ℂ} {δ : G → ℂ → ℂ}


variable (h : Action D δ) {w : ℂ → ℝ} (hw : Weight D δ w)

include h hw in
theorem Action.scalar {ι : Type} [SMul G ι] (J : ι → G → ℂ → ℝ)
    (hs : ∀ c g z, z ∈ D → ContDiffAt ℝ ∞ (J c g) z) :
    ∃ φ : ι → ℂ → ℝ, (∀ c z, z ∈ D → ContDiffAt ℝ ∞ (φ c) z) ∧
      ∀ c, (∀ g k z, z ∈ D → J c (g*k) z = J (k • c) g (δ k z) + J c k z) →
        ∀ k z, z ∈ D → φ (k • c) (δ k z) = J c k z + φ c z := by
  let φ (c : ι) (z : ℂ) := -(∑ᶠ g, w (δ g z) * J c g z)
  refine ⟨φ,fun c z hz =>
    (h.sum_smooth hw.compact hw.inside hw.smooth _ (hs c) z hz).neg,?_⟩
  intro c hc k z hz
  have he : (∑ᶠ g, w (δ g z) * J c g z) =
      (∑ᶠ g, w (δ g (δ k z)) * (J (k • c) g (δ k z) + J c k z)) := by
    have he := finsum_comp_equiv (Equiv.mulRight k) (f := fun g => w (δ g z) * J c g z)
    change (∑ᶠ g, w (δ (g*k) z) * J c (g*k) z) = _ at he
    simpa only [hc _ _ _ hz,h.mul _ _ _ hz] using he.symm
  obtain ⟨S,hS⟩ := h.finite_near hw.compact hw.inside (h.inside k _ hz)
  have hs (K : G → ℝ) : support (fun g => w (δ g (δ k z)) * K g) ⊆ S :=
    fun g hg => hS.self_of_nhds g (subset_tsupport _ (left_ne_zero_of_mul hg))
  have he' : (∑ g ∈ S, w (δ g (δ k z))) = 1 := by
    have ht : support (fun g => w (δ g (δ k z))) ⊆ S :=
      fun g hg => hS.self_of_nhds g (subset_tsupport _ hg)
    rw [← finsum_eq_sum_of_support_subset _ ht,hw.total _ (h.inside k _ hz)]
  unfold φ
  rw [he,finsum_eq_sum_of_support_subset _ (hs _),finsum_eq_sum_of_support_subset _ (hs _)]
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,he']
  ring

end Weighted
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
