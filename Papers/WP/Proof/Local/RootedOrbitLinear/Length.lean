import Papers.WP.Proof.Local.RootedOrbitLinear.PositiveDensity
import Papers.WP.Proof.Local.BoundedCarrierCounting.PositiveLengths
import Papers.WP.Proof.RandomGeometry.GeneralPlanarCutIntegralBound

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
universe u v w z
namespace WP.V5.Stage1.RootedOrbitLinear
open Set MeasureTheory WP.External WP.Critical WP.RandomGeometry WP.V5.GenuineChildCut
open WP.V5.Stage1.CarrierCount WP.V5.Stage1.BoundedCarrierCount
open scoped Classical ENNReal BigOperators
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The actual positive-length Jacobian is bounded by its literal closed
box integral, including dimension zero. -/
theorem actual_positive_twist_integral_le (r : ℕ) (W : ℝ) (hW : 0≤W) :
    (∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
      ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)≤ENNReal.ofReal ((W^2/2)^r) := by
  refine (positive_length_box_lintegral_le_closed r W (fun x =>∏e,ENNReal.ofReal (x e))).trans_eq ?_
  rw [←pantsBoxMeasure_eq_restrict]
  exact pantsBox_lintegral_weight r W hW

/-- Finite lower-integral superadditivity requires no new joint WP-slice
measurability assumption. The coefficient is the ORIGINAL orientation index. -/
theorem actual_normalized_length_sum_le {g n r M : ℕ} (W C : ℝ)
    (hW : 0≤W) (hC : 0≤C)
    (hb : ∀x : Fin r→ℝ,(∀e,x e∈Icc (0 : ℝ) W) →
      (∑'o : T.Orbit g n r,((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
        ENNReal.ofReal ((T.cut o).volumeProduct G x/cuspVolume G g n))≤ENNReal.ofReal C) :
    (∑o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
      ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
        (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
          ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n))*
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)≤
      ENNReal.ofReal (C*(W^2/2)^r) := by
  classical
  let mu := positiveLengthMeasure.restrict {x : PositiveLengths r | ∀e,x.val e≤W}
  let F : T.Orbit g n r→PositiveLengths r→ℝ≥0∞ := fun o x =>
    (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
      ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n))*
        ∏e,ENNReal.ofReal (x.val e)
  have hsum (s : Finset (T.Orbit g n r)) :
      (∑o∈s,∫⁻x,F o x ∂mu)≤∫⁻x,∑o∈s,F o x ∂mu := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert o s ho ih =>
      simp only [Finset.sum_insert ho]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
  have hcoef (o : T.Orbit g n r) :
      ((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹≤1 := by
    apply ENNReal.inv_le_one.mpr
    exact_mod_cast (Nat.succ_le_of_lt (T.cut o).orientationStabilizerIndex_pos)
  have hs : MeasurableSet {x : PositiveLengths r | ∀e,x.val e≤W} := by
    have hi (e : Fin r) : Measurable (fun x : PositiveLengths r =>x.val e) :=
      (measurable_pi_apply e).comp measurable_subtype_coe
    simpa only [Set.ofPred_forall] using MeasurableSet.iInter
      (fun e : Fin r =>measurableSet_le (hi e) measurable_const)
  calc
    _ ≤ ∑o : T.Orbit g n r,∫⁻x,F o x ∂mu :=
      Finset.sum_le_sum (fun o _ =>(mul_le_mul' (hcoef o) le_rfl).trans_eq (one_mul _))
    _ ≤ ∫⁻x,∑o : T.Orbit g n r,F o x ∂mu := hsum Finset.univ
    _ ≤ ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
        ENNReal.ofReal C*∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
      apply setLIntegral_mono' hs
      intro x hx
      dsimp only [F]
      rw [←Finset.sum_mul]
      apply mul_le_mul' _ le_rfl
      simpa only [tsum_fintype] using hb x.val (fun e =>⟨(x.property e).le,hx e⟩)
    _ = ENNReal.ofReal C*(∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
        ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C*ENNReal.ofReal ((W^2/2)^r) :=
      mul_le_mul' le_rfl (actual_positive_twist_integral_le r W hW)
    _ = _ := (ENNReal.ofReal_mul hC).symm

/-- Complete actual class/root/physical-length source kernel is O(g),
with ONE constant before ALL g,n in the positive compact-density regime. -/
theorem actual_ordered_root_length_positive_compact_linear
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (r M : ℕ) (W ell U : ℝ) (hW : 0≤W) (hell : 0<ell) (hLU : ell≤U) :
    ∃ (C : ℝ) (N0 : ℕ),0<C ∧ 2≤N0 ∧ ∀g n : ℕ,
      N0≤g → (n : ℝ)/(g : ℝ)∈Icc ell U →
      (∑o : T.Orbit g n r,((T.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
          (((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
            ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G g n))*
              ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)≤ENNReal.ofReal (C*(g : ℝ)) := by
  obtain ⟨C,N0,hC,hN0,hb⟩ := actual_eligible_orbit_positive_compact_linear P G H T r M
    W ell U hW hell hLU
  refine ⟨C*(W^2/2)^r+1,N0,by positivity,hN0,?_⟩
  intro g n hg hd
  refine (actual_normalized_length_sum_le T W (C*(g : ℝ)) hW (by positivity)
    (hb g n hg hd)).trans (ENNReal.ofReal_le_ofReal ?_)
  have hh : 0≤(g : ℝ) := Nat.cast_nonneg g
  nlinarith

end WP.V5.Stage1.RootedOrbitLinear
