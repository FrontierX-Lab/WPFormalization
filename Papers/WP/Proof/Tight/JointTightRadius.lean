import Papers.WP.Proof.Tight.JointTightMarkedArc
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates

/-! Taking the axis of a short returning subarc only incurs a controlled
error. The complementary arc pays for both perpendiculars. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightRadius
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open WP.V5.Local.Statements WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding

local notation "W₀" => actualCanonicalPositiveWPSource
  jointGeometry.toIntersectionRealization actual_joint_cohomological_comparison
open WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum WP.V5.Local.CoreCover
open WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.ActualCutFibres
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift ConvexDomain
open TightFill
open WP.V5.Local.BorderedWP
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCompactCore CyclicCoordinates Metric

lemma double (L : ℝ) : Real.cosh L - 1 = 2 * Real.sinh (L / 2) ^ 2 := by
  have h := Real.cosh_two_mul (L / 2)
  rw [show 2 * (L / 2) = L by ring] at h
  linarith only [h,Real.cosh_sq_sub_sinh_sq (L / 2)]

lemma ratio (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (z : ℍ) :
    Real.sinh (dist z (A • z) / 2) = Real.sinh (translationLength A / 2) *
      Real.cosh (infDist z (range (hyperbolicAxis A hA))) := by
  let d := dist z (A • z)
  let L := translationLength A
  let w := infDist z (range (hyperbolicAxis A hA))
  have hd : 0 ≤ d := dist_nonneg
  have hL : 0 < L := translationLength_pos A hA
  have hw : Real.cosh w ^ 2 = 1 + (coordinates A hA z).1 ^ 2 := by
    have he := Real.cosh_sq_sub_sinh_sq w
    have hs : Real.sinh w = |(coordinates A hA z).1| := by
      rw [show w = _ from infDist_hyperbolicAxis A hA z, Real.sinh_arsinh]
    rw [hs,sq_abs] at he
    linarith only [he]
  change Real.sinh (d / 2) = Real.sinh (L / 2) * Real.cosh w
  apply (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (by positivity))
    (mul_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) (Real.cosh_pos w).le)).mp
  have hc : Real.cosh d = Real.cosh L + (Real.cosh L - 1) * (coordinates A hA z).1 ^ 2 :=
    cosh_hyperbolic_displacement A hA z
  linear_combination (norm := ring)
    - (double d) / 2 + hc / 2 + (double L) * (1 + (coordinates A hA z).1 ^ 2) / 2 -
      hw * Real.sinh (L / 2) ^ 2

lemma error (d L w δ : ℝ) (hδ : 0 < δ) (hL : δ ≤ L)
    (hr : Real.sinh (d / 2) = Real.sinh (L / 2) * Real.cosh w) :
    w ≤ d / 2 + 2 / δ := by
  have hs : δ / 2 ≤ Real.sinh (L / 2) :=
    (by linarith : δ / 2 ≤ L / 2).trans (Real.self_le_sinh_iff.mpr (by linarith))
  have hc : Real.exp w / 2 ≤ Real.cosh w := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-w)]
  have hm := (mul_le_mul hs hc (by positivity) (by linarith)).trans_eq hr.symm
  have hh : Real.sinh (d / 2) ≤ Real.exp (d / 2) / 2 := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(d / 2))]
  have he : Real.exp (w - d / 2) ≤ 2 / δ := by
    rw [Real.exp_sub,div_le_div_iff₀ (Real.exp_pos _) hδ]
    linarith
  linarith [Real.add_one_le_exp (w - d / 2)]

variable {Λ : SurfaceGroup} (b : PSLAxis Λ)

theorem nearby (z : ℍ) (δ : ℝ) (hδ : 0 < δ) (hl : δ ≤ b.period) :
    ∃ x ∈ range b.axis, dist z x ≤ dist z ((b.deck : PSL2) • z) / 2 + 2 / δ := by
  let l := classicalLift (Deck Λ) Λ.property.2
  let γ := l.equivalence.symm b.deck
  have hγ : l.equivalence γ = b.deck := l.equivalence.apply_symm_apply _
  have hm : (QuotientGroup.mk (γ : SL(2, ℝ)) : PSL2) = (b.deck : PSL2) :=
    (l.projects γ).trans (congrArg Subtype.val hγ)
  have ha : IsAxial (b.deck : PSL2) := ⟨b.axis,b.isometry,b.period,b.period_pos,b.translates⟩
  have ht := (isAxial_mk_iff _).mp (hm.symm ▸ ha)
  have hf := isometry_hyperbolicAxis γ ht
  have htr (s) : (b.deck : PSL2) • hyperbolicAxis γ ht s =
      hyperbolicAxis γ ht (s + translationLength γ) := by
    rw [← hγ,lift_action]
    exact hyperbolicAxis_translates γ ht s
  have he : b.period = translationLength γ :=
    (pslWaistLength_eq_period _ b.axis b.isometry _ b.period_pos b.translates).symm.trans
      (pslWaistLength_eq_period _ _ hf _ (translationLength_pos γ ht) htr)
  have hset : range b.axis = range (hyperbolicAxis γ ht) :=
    (axisSet_eq_range _ b.axis b.isometry _ b.period_pos b.translates).symm.trans
      (axisSet_eq_range _ _ hf _ (translationLength_pos γ ht) htr)
  have hc : IsClosed (range b.axis) := b.isometry.isClosedEmbedding.isClosed_range
  obtain ⟨x,hx,hv⟩ := hc.exists_infDist_eq_dist (range_nonempty _) z
  refine ⟨x,hx,?_⟩
  rw [← hv,hset,← hγ,lift_action]
  exact error _ _ _ δ hδ (hl.trans_eq he) (ratio γ ht z)

theorem join (a : PSLAxis Λ) {s t : ℝ} (hst : s < t) (hshort : t - s < a.period)
    (hb : (b.deck : PSL2) • a.axis s = a.axis t)
    (δ : ℝ) (hδ : 0 < δ) (hl : δ ≤ b.period) :
    ∃ x ∈ range b.axis, dist ((b.deck : PSL2) • x) ((a.deck : PSL2) • x) ≤
      a.period + 4 / δ := by
  obtain ⟨x,hx,h⟩ := nearby b (a.axis s) δ hδ hl
  rw [hb,a.isometry.dist_eq,Real.dist_eq,abs_sub_comm,abs_of_pos (sub_pos.mpr hst)] at h
  refine ⟨x,hx,(dist_triangle4 _ ((b.deck : PSL2) • a.axis s)
    ((a.deck : PSL2) • a.axis s) _).trans ?_⟩
  rw [(isometry_smul ℍ (b.deck : PSL2)).dist_eq,
    (isometry_smul ℍ (a.deck : PSL2)).dist_eq,hb,a.translates,
    a.isometry.dist_eq,Real.dist_eq,abs_of_neg (by linarith : t - (s + a.period) < 0),
    dist_comm x]
  linarith [show 4 / δ = 2 * (2 / δ) by ring]

end WP.V5.GenuineChildCut.TightRadius
end
