import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanClosedPeriod

/-! Restriction of a compact partition to the chosen vertical lift of a waist. -/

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


open Pieces.Moving Plane Physical.Liouville.Puncture

variable (h : Action D δ) {w : ℂ → ℝ} (hw : Weight D δ w)

def line (t : ℝ) : ℂ := Real.exp t * Complex.I

theorem line_im (t : ℝ) : (line t).im = Real.exp t := by simp [line, -Complex.ofReal_exp]

theorem line_deriv (t : ℝ) : HasDerivAt line (line t) t :=
  (Real.hasDerivAt_exp t).ofReal_comp.mul_const Complex.I

theorem line_cont : Continuous line := continuous_iff_continuousAt.mpr fun t =>
  (line_deriv t).continuousAt

omit [Group G] in
include hw in
theorem line_compact (hi : ∀ z ∈ D, 0 < z.im) : HasCompactSupport (w ∘ line) := by
  have hc : ContinuousOn (fun z : ℂ => Real.log z.im) (tsupport w) :=
    Complex.continuous_im.continuousOn.log fun z hz => (hi z (hw.inside hz)).ne'
  refine HasCompactSupport.intro ((show IsCompact _ from hw.compact).image_of_continuousOn hc) ?_
  intro t ht
  by_contra h₀
  exact ht ⟨line t,subset_tsupport w h₀,by simp only [line_im, Real.log_exp]⟩

variable {T : ℝ} (ht : 0 < T) (a : G)
    (ha : ∀ i : ℤ, ∀ t : ℝ, δ (a ^ i) (line t) = line (t + i • T))
    (hm : ∀ t, line t ∈ D)
    (hp : ∀ g t, δ g (line t) ∈ tsupport w → ∃ i : ℤ, a ^ i = g)

include h hw ht ha hm hp in
theorem line_sums :
    ∃ S : Finset ℤ, ∀ t ∈ Ioc (0 : ℝ) T,
      (∑ i ∈ S, w (line (t + i • T))) = 1 ∧ ∀ i ∉ S, w (line (t + i • T)) = 0 := by
  classical
  let p := fun i : ℤ => a ^ i
  have hi : Function.Injective p := by
    intro i j hij
    have he := congrArg (fun g => (δ g (line 0)).im) hij
    simp only [p,ha,line_im,zero_add,Real.exp_eq_exp,zsmul_eq_mul] at he
    exact_mod_cast mul_right_cancel₀ ht.ne' he
  let K := line '' Icc (0 : ℝ) T
  have hk : IsCompact K := isCompact_Icc.image line_cont
  have hd : K ⊆ D := image_subset_iff.mpr fun t _ => hm t
  have hL := h.proper K _ hk hd hw.compact hw.inside
  have hS := hL.preimage hi.injOn
  let S := hS.toFinset
  refine ⟨S,fun t ht' => ?_⟩
  have he (g : G) (hne : w (δ g (line t)) ≠ 0) :
      g ∈ {k | (δ k '' K ∩ tsupport w).Nonempty} :=
    ⟨_,mem_image_of_mem _ (mem_image_of_mem _ (Ioc_subset_Icc_self ht')),subset_tsupport w hne⟩
  have hb : support (fun g => w (δ g (line t))) ⊆ S.image p := by
    intro g hg
    obtain ⟨i,hi⟩ := hp g t (subset_tsupport w hg)
    exact Finset.mem_image.mpr ⟨i,hS.mem_toFinset.mpr (show p i ∈ _ from
      (show p i = g from hi).symm ▸ he g hg),hi⟩
  constructor
  · rw [← hw.total _ (hm t),finsum_eq_sum_of_support_subset _ hb,Finset.sum_image hi.injOn]
    simp only [p,ha]
  · intro i hi'
    rw [← ha]
    exact Classical.byContradiction fun hne => hi' (hS.mem_toFinset.mpr (he (p i) hne))

end Weighted
end Shore

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
