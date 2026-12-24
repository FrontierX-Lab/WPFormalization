import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.NativePlanarFixedAllocation

/-! The fixed planar allocation estimate for every rank, including two planar sides. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups BigOperators
universe u v w z

namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps
open WP.V5.SourceCuspLabels
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u, v, w, z} G H) {g n r : ℕ}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
  (Slices : ClassicalBorderedSlices W₀)

private theorem other_genus (o : TwoSideOrbit T g n r)
    (R : (dipoleSkeleton r).Realization (T.cut o.val)) (h : R.genus 0 = 0) :
    R.genus 1 = g + 1 - r := by
  have he := T.cut_euler o.val
  rw [← R.genus_sum, Fin.sum_univ_two, o.property.1, h] at he
  omega

private theorem planar_assignment_unique (o p : TwoSideOrbit T g n r)
    (R : (dipoleSkeleton r).Realization (T.cut o.val))
    (S : (dipoleSkeleton r).Realization (T.cut p.val))
    (ho : R.genus 0 = 0) (hp : S.genus 0 = 0) (he : R.cusps = S.cusps) : o = p := by
  have hg : R.genus = S.genus := by
    funext b
    fin_cases b
    · exact ho.trans hp.symm
    · exact (other_genus T o R ho).trans (other_genus T p S hp).symm
  have hD : (dipoleSkeleton r).cutData R.genus R.cusps =
      (dipoleSkeleton r).cutData S.genus S.cusps := by rw [hg, he]
  have I := R.isomorphism
  rw [hD] at I
  exact Subtype.ext (T.cut_classifies o.val p.val ⟨I.trans S.isomorphism.symm⟩)

private theorem planar_allocation_integral (o : TwoSideOrbit T g n r)
    (R : (dipoleSkeleton r).Realization (T.cut o.val))
    (hg : 3 ≤ g) (hn : 1 ≤ n) (h : R.genus 0 = 0) (a : ℕ)
    (ha : cutCuspHistogram R.cusps 0 = a) (u : ℝ) :
    let L := 2 * Real.pi * u * ((a + r - 2 : ℕ) : ℝ)
    (r.factorial : ℝ≥0∞)⁻¹ * (ENNReal.ofReal (volumeModel P g n))⁻¹ *
        ENNReal.ofReal (cutCuspVolume P (T.cut o.val) * Real.exp L *
          L ^ (2 * r) / ((2 * r).factorial : ℝ)) =
      ENNReal.ofReal (allocationIntegralTerm P g n 0 (g + 1 - r) r a u) := by
  have hV : 0 < volumeModel P g n := by
    rw [← WP.Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)]
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n (by unfold Stable; omega) hn
  have hfac : (0 : ℝ) < r.factorial := by positivity
  dsimp only
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hfac,
    ← ENNReal.ofReal_inv_of_pos hV, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [dipole_volume_product P R, h, ha, other_genus T o R h]
  simp only [allocationIntegralTerm, mul_zero, zero_add]
  ring

set_option maxHeartbeats 3200000 in
-- The original WP integration identity and its cusp labels use the same dependent lift.
include Slices in
open Classical in
/-- For fixed a, count unordered common boundaries with a planar side having a cusps.
At rank g + 1 both sides are planar. Either side may witness the condition and a cut
with two qualifying sides contributes only once. -/
theorem native_planar_fixed_cusp_integral_all_ranks
    (hg : 3 ≤ g) (hn : 1 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β
      (show WP.Stable g n by unfold WP.Stable; omega))
    (hr : 2 ≤ r) (a : ℕ) (ha : a ≤ n) (u : ℝ) (hu : 0 ≤ u) :
    let K := {o : TwoSideOrbit T g n r // ∃ R : (dipoleSkeleton r).Realization (T.cut o.val),
      R.genus 0 = 0 ∧ cutCuspHistogram R.cusps 0 = a}
    let L := 2 * Real.pi * u * ((a + r - 2 : ℕ) : ℝ)
    let C (X : G.Moduli g n (fun _ => 0)) :=
      ∑ o : K, nativeUnorderedTwoSideCount A hc T W₀ β X o.val.val L
    Measurable C ∧
      (∫⁻ X, C X ∂wpProbability G g n) ≤ ENNReal.ofReal
        (((n.choose a : ℝ) * volumeModel P 0 (a + r) * volumeModel P (g + 1 - r) (n - a + r) /
          volumeModel P g n) * Real.exp L * L ^ (2 * r) /
            ((r.factorial : ℝ) * ((2 * r).factorial : ℝ))) := by
  intro K L C
  let F (o : K) (X : G.Moduli g n (fun _ => 0)) :=
    nativeUnorderedTwoSideCount A hc T W₀ β X o.val.val L
  let w := allocationIntegralTerm P g n 0 (g + 1 - r) r a u
  have hLaw (o : K) := native_unordered_two_side_integral_bound A hc T W₀ β Slices hg hn hLabels
    (by omega) o.val.val o.val.property L (by dsimp only [L]; positivity)
  have hEach (o : K) : (∫⁻ X, F o X ∂wpProbability G g n) ≤ ENNReal.ofReal w :=
    (hLaw o).2.trans_eq (planar_allocation_integral T o.val o.property.choose hg hn
      o.property.choose_spec.1 a o.property.choose_spec.2 u)
  let assign (o : K) := o.property.choose.cusps
  let weight (s : Fin n → Fin 2) : ℝ := if cutCuspHistogram s 0 = a then w else 0
  have hNonneg : 0 ≤ w := allocationIntegralTerm_nonneg P g n 0 (g + 1 - r) r a hn (by omega) u
  have hWeight (s : Fin n → Fin 2) : 0 ≤ weight s := by
    unfold weight
    split_ifs
    · exact hNonneg
    · exact le_rfl
  have hId (o : K) : weight (assign o) = w := ite_eq_left o.property.choose_spec.2
  have hAssign : Function.Injective assign := by
    intro o p he
    exact Subtype.ext (planar_assignment_unique T o.val p.val o.property.choose p.property.choose
      o.property.choose_spec.1 p.property.choose_spec.1 he)
  have hSum : (∑ o : K, weight (assign o)) ≤ (n.choose a : ℝ) * w := by
    rw [← Finset.sum_image hAssign.injOn]
    calc
      _ ≤ ∑ s, weight s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => hWeight s)
      _ = _ := by
        change (∑ s : Fin n → Fin 2, (if cutCuspHistogram s 0 = a then w else 0)) = _
        rw [separating_cusp_assignment_sum n (fun b => if b = a then w else 0),
          Finset.sum_eq_single a]
        · simp [nsmul_eq_mul]
        · intro b _ hne
          simp [hne]
        · intro he
          exact (he (Finset.mem_range.mpr (by omega))).elim
  refine ⟨Finset.measurable_sum _ (fun o _ => (hLaw o).1), ?_⟩
  change (∫⁻ X, ∑ o : K, F o X ∂wpProbability G g n) ≤ _
  rw [lintegral_finsetSum _ (fun o _ => (hLaw o).1)]
  calc
    _ ≤ ∑ o : K, ENNReal.ofReal (weight (assign o)) :=
      Finset.sum_le_sum (fun o _ => (hId o).symm ▸ hEach o)
    _ = ENNReal.ofReal (∑ o : K, weight (assign o)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun o _ => hWeight (assign o))).symm
    _ ≤ ENNReal.ofReal ((n.choose a : ℝ) * w) := ENNReal.ofReal_le_ofReal hSum
    _ = _ := by
      congr 1
      simp only [w, allocationIntegralTerm, L, mul_zero, zero_add]
      ring

end WP.V5.CompetingCuts
