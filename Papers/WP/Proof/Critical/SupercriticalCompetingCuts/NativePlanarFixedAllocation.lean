import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.NativeTwoSideIntegral

/-! The fixed-allocation expected count in the planar display of Lemma L.1. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups Classical BigOperators
universe u v w z

namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.RandomGeometry
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicCusps
open WP.V5.SourceCuspLabels
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) {g n r : ℕ}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
  (Slices : ClassicalBorderedSlices W₀)

include Slices in
/-- The actual fixed-`a` expected count of planar common boundaries in the
small-rank branch of Lemma L.1. Each family is counted without ordering
its waist curves, and the binomial coefficient counts individual cusp
labels on its planar side. For this range the complementary side has
positive genus, so the planar side is unique. -/
theorem native_planar_fixed_cusp_integral_bound
    (hg : 3 ≤ g) (hn : 1 ≤ n)
    (hLabels : SourceLabelsAgreeAtLift A hc W₀ (chosenAmbientWPLift W₀ g n) β (show WP.Stable g n by unfold WP.Stable; omega))
    (hr : 2 ≤ r) (hrg : r ≤ g) (a : ℕ) (ha : a ≤ n) (u : ℝ) (hu : 0 ≤ u) :
    let hr₀ : 0 < r := by omega
    let K := {o : TwoSideOrbit T g n r // (twoSideAllocation T hr₀ o).1.val = 0 ∧
      cutCuspHistogram (twoSideAllocation T hr₀ o).2 0 = a}
    let L := 2*Real.pi*u*((a+r-2 : ℕ):ℝ)
    let C (X : G.Moduli g n (fun _ => 0)) :=
      ∑ o : K, nativeUnorderedTwoSideCount A hc T W₀ β X o.val.val L
    Measurable C ∧
      (∫⁻ X, C X ∂wpProbability G g n) ≤ ENNReal.ofReal
        (((n.choose a:ℝ)*volumeModel P 0 (a+r)*volumeModel P (g-r+1) (n-a+r) /
          volumeModel P g n)*Real.exp L*L^(2*r)/((r.factorial:ℝ)*((2*r).factorial:ℝ))) := by
  intro hr₀ K L C
  let F (o : K) (X : G.Moduli g n (fun _ => 0)) :=
    nativeUnorderedTwoSideCount A hc T W₀ β X o.val.val L
  let w := allocationIntegralTerm P g n 0 (g+1-r) r a u
  have hLaw (o : K) := native_unordered_two_side_integral_bound A hc T W₀ β Slices hg hn hLabels
    (by omega) o.val.val o.val.property L (by dsimp only [L]; positivity)
  have hEach (o : K) : (∫⁻ X, F o X ∂wpProbability G g n) ≤ ENNReal.ofReal w := by
    have hGenus : (twoSideAllocation T hr₀ o.val).1.val = 0 := o.property.1
    have hCusp : cutCuspHistogram (twoSideAllocation T hr₀ o.val).2 0 = a := o.property.2
    have hL : 2*Real.pi*u*orbitFirstComplexity T hr₀ o.val = L := by
      rw [orbitFirstComplexity_eq,hGenus,hCusp]
      simp only [L, mul_zero, zero_add]
    have hh := twoSide_simplex_bound_eq_allocation T hg hn hr₀ o.val u
    dsimp only at hh
    rw [hL,hGenus,hCusp, Nat.sub_zero] at hh
    exact (hLaw o).2.trans_eq hh
  let assign (o : K) := (twoSideAllocation T hr₀ o.val).2
  let weight (s : Fin n → Fin 2) : ℝ := if cutCuspHistogram s 0 = a then w else 0
  have hNonneg : 0 ≤ w := allocationIntegralTerm_nonneg P g n 0 (g+1-r) r a hn (by omega) u
  have hWeight (s : Fin n → Fin 2) : 0 ≤ weight s := by
    unfold weight
    split_ifs
    · exact hNonneg
    · exact le_rfl
  have hId (o : K) : weight (assign o) = w := by
    have hCusp : cutCuspHistogram (assign o) 0 = a := o.property.2
    simp only [weight, hCusp, ite_true]
  have hAssign : Function.Injective assign := by
    intro o p he
    apply Subtype.ext
    apply twoSideAllocation_injective T hr₀
    apply Prod.ext
    · apply Fin.ext
      exact o.property.1.trans p.property.1.symm
    · exact he
  have hSum : (∑ o : K, weight (assign o)) ≤ (n.choose a:ℝ)*w := by
    rw [←Finset.sum_image hAssign.injOn]
    calc
      _ ≤ ∑ s, weight s :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => hWeight s)
      _ = _ := by
        change (∑ s : Fin n → Fin 2, (if cutCuspHistogram s 0 = a then w else 0)) = _
        rw [separating_cusp_assignment_sum n (fun b => if b=a then w else 0),
          Finset.sum_eq_single a]
        · simp [nsmul_eq_mul]
        · intro b _ hne
          simp [hne]
        · intro he
          exact (he (Finset.mem_range.mpr (by omega))).elim
  refine ⟨Finset.measurable_sum _ (fun o _ => (hLaw o).1),?_⟩
  change (∫⁻ X, ∑ o : K, F o X ∂wpProbability G g n) ≤ _
  rw [lintegral_finsetSum _ (fun o _ => (hLaw o).1)]
  calc
    _ ≤ ∑ o : K, ENNReal.ofReal (weight (assign o)) :=
      Finset.sum_le_sum (fun o _ => (hId o).symm ▸ hEach o)
    _ = ENNReal.ofReal (∑ o : K, weight (assign o)) :=
      (ENNReal.ofReal_sum_of_nonneg (fun o _ => hWeight (assign o))).symm
    _ ≤ ENNReal.ofReal ((n.choose a:ℝ)*w) := ENNReal.ofReal_le_ofReal hSum
    _ = _ := by
      congr 1
      dsimp only [w, allocationIntegralTerm, L]
      simp only [mul_zero, zero_add]
      rw [show g-r+1 = g+1-r by omega]
      ring

end WP.V5.CompetingCuts
