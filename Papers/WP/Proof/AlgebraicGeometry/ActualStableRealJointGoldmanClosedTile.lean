import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedFlux

/-! Change of variables on a compact test support and its finitely many active translates. -/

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


variable {w u v τ F : ℂ → ℝ} {b : ℂ → ℂ} {K : Set ℂ}

omit [Group G] in
theorem change_tile (hw : Weight D δ w) (hk : IsCompact K)
    (hi : Integrable (fun z => u z * τ z))
    (hd : ∀ z ∈ K, DifferentiableAt ℝ b z) (hb : InjOn b K)
    (hv : ∀ z ∈ K, v (b z) = u z)
    (ht : ∀ z ∈ K, |(fderiv ℝ b z).det| * F (b z) = τ z) :
    Integrable ((b '' K).indicator fun y => w y * F y * v y) ∧
    IntegrableOn (fun z => w (b z) * (u z * τ z)) K ∧
    (∫ y, (b '' K).indicator (fun x => w x * F x * v x) y) =
      ∫ z in K, w (b z) * (u z * τ z) := by
  have hc : ContinuousOn b K := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hm := (hk.image_of_continuousOn hc).measurableSet
  have hj : IntegrableOn (fun z => w (b z) * (u z * τ z)) K := by
    obtain ⟨B,hB⟩ := hw.smooth.continuous.norm.bddAbove_range_of_hasCompactSupport hw.compact.norm
    exact hi.integrableOn.bdd_mul
      ((hw.smooth.continuous.comp_continuousOn hc).aestronglyMeasurable hk.measurableSet)
      (Eventually.of_forall fun z => hB (mem_range_self (b z)))
  have hy (z : ℂ) (hz : z ∈ K) := (hd z hz).hasFDerivAt.hasFDerivWithinAt (s := K)
  let f := fun y => w y * F y * v y
  have he : EqOn (fun z => |(fderiv ℝ b z).det| • f (b z))
      (fun z => w (b z) * (u z * τ z)) K := by
    intro z hz
    simp only [f,hv z hz,← ht z hz,smul_eq_mul]
    ring
  rw [integrable_indicator_iff hm,integral_indicator hm,
    integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hk.measurableSet hy hb,
    integral_image_eq_integral_abs_det_fderiv_smul volume hk.measurableSet hy hb]
  exact ⟨(integrableOn_congr_fun he hk.measurableSet).mpr hj,hj,
    setIntegral_congr_fun hk.measurableSet he⟩


set_option maxHeartbeats 650000 in
-- Integrate on the disjoint translates of this chart that meet the compact upstairs weight.
theorem tile (h : Action D δ) (hw : Weight D δ w) (hk : IsCompact K)
    (hu : ∀ z ∉ K, u z = 0) (hi : Integrable (fun z => u z * τ z))
    (hd : ∀ z ∈ K, DifferentiableAt ℝ b z)
    (hb : ∀ z ∈ K, b z ∈ D)
    (he : ∀ g l z, z ∈ K → ∀ y ∈ K, δ g (b z) = δ l (b y) → g = l ∧ z = y)
    (hv : ∀ g z, z ∈ K → v (δ g (b z)) = u z)
    (ho : ∀ y ∈ D, v y ≠ 0 → ∃ g z, z ∈ K ∧ δ g (b z) = y)
    (ht : ∀ g z, z ∈ K → |(fderiv ℝ (δ g ∘ b) z).det| * F (δ g (b z)) = τ z) :
    Integrable (fun y => w y * F y * v y) ∧
    (∫ y, w y * F y * v y) = ∫ z, u z * τ z := by
  classical
  let J := fun g => δ g ∘ b
  let f := fun y => w y * F y * v y
  let A := fun g => (J g '' K).indicator f
  let B := fun g z => w (J g z) * (u z * τ z)
  have hc : ContinuousOn b K := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hs := h.proper (b '' K) _ (hk.image_of_continuousOn hc) (image_subset_iff.mpr hb)
    hw.compact hw.inside
  let S := hs.toFinset
  have hS (g) (z) (hz : z ∈ K) (h₀ : w (δ g (b z)) ≠ 0) : g ∈ S :=
    hs.mem_toFinset.mpr ⟨_,mem_image_of_mem _ (mem_image_of_mem _ hz),subset_tsupport w h₀⟩
  have htd (g) (z) (hz : z ∈ K) : DifferentiableAt ℝ (J g) z :=
    ((h.smooth g _ (hb _ hz)).differentiableAt (by simp)).comp z (hd z hz)
  have hti (g) : InjOn (J g) K := fun z hz y hy h' => (he g g z hz y hy h').2
  have hm (g) := change_tile hw hk hi (htd g) (hti g) (hv g) (ht g)
  have h₁ : f = fun y => ∑ g ∈ S, A g y := by
    funext y
    by_cases hy : f y = 0
    · simp [A,indicator,hy]
    have hn := right_ne_zero_of_mul hy
    have hw₀ := left_ne_zero_of_mul (left_ne_zero_of_mul hy)
    obtain ⟨g,z,hz,rfl⟩ := ho y (hw.inside (subset_tsupport w hw₀)) hn
    rw [Finset.sum_eq_single_of_mem g (hS g _ hz hw₀)]
    · exact (indicator_of_mem (mem_image_of_mem (J g) hz) f).symm
    intro l _ hne
    apply indicator_of_notMem
    rintro ⟨y,hy',he'⟩
    exact hne (he l g y hy' z hz he').1
  have h₂ : EqOn (fun z => ∑ g ∈ S, B g z) (fun z => u z * τ z) K := by
    intro z hz
    have hs' : support (fun g => w (δ g (b z))) ⊆ S := fun g h' => hS g z hz h'
    simp only [B,J,comp_apply,← Finset.sum_mul,← finsum_eq_sum_of_support_subset _ hs',
      hw.total _ (hb z hz),one_mul]
  have h₃ : ∀ z ∉ K, u z * τ z = 0 := fun z hz => by rw [hu z hz,zero_mul]
  change Integrable f ∧ (∫ y, f y) = _
  rw [h₁,← setIntegral_eq_integral_of_forall_compl_eq_zero h₃,
    ← setIntegral_congr_fun hk.measurableSet h₂,
    integral_finsetSum _ (fun g _ => (hm g).1),integral_finsetSum _ (fun g _ => (hm g).2.1)]
  exact ⟨integrable_finsetSum S (fun g _ => (hm g).1),Finset.sum_congr rfl fun g _ => (hm g).2.2⟩

end Weighted
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
