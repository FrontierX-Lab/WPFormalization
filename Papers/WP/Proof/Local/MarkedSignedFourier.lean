import Papers.WP.Proof.Local.MarkedSignedProduct

/-! Joint Fourier convergence of height and signed label on the physical contour clock. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry
open OrdinarySpatialCylinder
open WP.V5.Brownian.MeasuredReroot
open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
open WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open WP.V5.Brownian.TangentCoding
local instance jointActualSpace : MeasurableSpace C(I, ℝ) := borel _
local instance jointActualBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

variable {k : ℕ} (s x : Fin k → I) (d b : Fin k → ℝ)

theorem physicalTest_difference :
    Tendsto (fun n : ℕ =>
      (∫ t, physicalTest s x d b (n+1) t ∂ChildLaw.conditionedChild (n+1)) -
      (∫ t, arityTest s x d b (n+1) t ∂ChildLaw.conditionedChild (n+1)))
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let L := (∑ j, |d j|) + ∑ j, |b j|
  have hL : 0 ≤ L := by unfold L; positivity
  let a := ε / (2 * (L + 1))
  have ha : 0 < a := by unfold a; positivity
  have he : L * a ≤ ε / 2 := by
    rw [show a = ε / (2 * (L + 1)) from rfl, ← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  have hδ : 0 < ε / 16 := by positivity
  obtain ⟨r,_,h⟩ := original_child_signed_modulus hδ ha
  filter_upwards [child_height_close a _ ha hδ,(tendsto_add_atTop_nat 1).eventually h]
    with n hh hs
  let N := n + 1
  let μ := ChildLaw.conditionedChild N
  have : IsProbabilityMeasure μ := ChildLaw.conditionedChild_probability N (Nat.succ_pos n)
  let A := heightError a ∪ (signedGood N r a)ᶜ
  have hm : μ.real A ≤ ε / 16 + ε / 16 := by
    refine (measureReal_union_le _ _).trans (add_le_add hh.le ?_)
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ.le).mp hs
  rw [dist_zero_right]
  have hl := bounded_test_difference (μ := μ) (physicalTest_measurable s x d b N)
    (arityTest_measurable s x d b N) (physicalTest_norm s x d b N)
    (arityTest_norm s x d b N) A (mul_nonneg hL ha.le) (fun _ ht => physicalTest_error s x d b ht)
  refine hl.trans_lt ?_
  change L * a + μ.real A * 2 < ε
  linarith

theorem original_child_signed_characteristic :
    Tendsto (fun n : ℕ => ∫ t, linearTest s d (finiteNormalizedContourHeight t) *
      signedPhase b x (signedValue (n+1) t) ∂ChildLaw.conditionedChild (n+1))
      atTop (𝓝 (∫ p : C(I, ℝ) × C(I, ℝ),
        linearTest s d (originalBCContourHeightScale • p.1) *
        linearTest x b (labelRatio • p.2)
          ∂(unitSnakePairLaw : Measure (C(I, ℝ) × C(I, ℝ))))) := by
  have ht := (physicalTest_difference s x d b).add (original_rank_joint_characteristic s x d b)
  rw [zero_add] at ht
  exact ht.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
