import Papers.WP.Proof.Local.FiniteDensityLaw.OriginalNonleadingAllocation
import Papers.WP.Proof.Local.FiniteDensityLaw.W4Nonleading
import Papers.WP.Proof.Local.ActualCompleteKernelMean.Unbox

/-! Proposition W.4 on an original one-root pattern, over the entire
positive orthant of the literal signed WP expansion (W.7). -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology
namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.SourceSlotRealization WP.V5.ExteriorSource WP.V5.SourceUnbox WP.V5.SourceLabels
open WP.V5.Stage1.RootedNonleading WP.V5.Stage1.ProfileNonleading
open WP.V5.Spectral WP.V5.RootFunctional WP.V5.RawFibre WP.V5.GenuineChildCut
open WP.V5.RootRegularity WP.V5.GlobalAllocation WP.V5.NativeRootBudget
open WP.V5.OuterAssembly WP.V5.CutEdgeReindex WP.V5.CompleteMean

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
    F a b st L hL R hR j hj f ((S.typeSource a b st).toOriginal L hL (toModuli rho)) =
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

/-- The nonleading contribution is the integral of exactly the original
nonleading exterior allocations, with the original WP normalization. -/
def nonleadingPatternIntegral {k : ℕ} (p : SlotPattern k)
    (g n h a : ℕ) (hr : WP.Stable h (a+k))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) : ℝ :=
  ∫ y, nonleadingExteriorKernel p g n h a hr F y R hR j hj f ∂positiveLengthMeasure

include hF in
/-- Original nonleading integrations admit the same genuine cutoff proved
for each actual exterior allocation in (W.7). All terms are integrable
on the full positive orthant. -/
theorem original_nonleading_pattern_unboxed
    (T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (hg : WP.Stable g n)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (hLarge : rootCap R j+2 < g)
    {k : ℕ} (p : SlotPattern k) (h a : ℕ) (hr : WP.Stable h (a+k))
    (hBudget : 2*h+a+k ≤ rootCap R j+2) (f : BorelWindowTest R j) :
    Integrable (fun y => nonleadingExteriorKernel p g n h a hr F y R hR j hj f)
      positiveLengthMeasure ∧
      nonleadingPatternIntegral F p g n h a hr R hR j hj f =
        ∫ y, nonleadingExteriorKernel p g n h a hr F y R hR j hj f
          ∂orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) := by
  let _ : Finite (ExteriorAllocation p g n h a) := finiteExteriorAllocation p g n h a hr
  let _ : Fintype (ExteriorAllocation p g n h a) := Fintype.ofFinite _
  let ker (E : ExteriorAllocation p g n h a) (y : PositiveLengths (Fintype.card p.Edge)) :=
    if OriginalLeading (skeleton p) {root p} (fun _ => h)
        ((exteriorAllocationEquiv p g n h a hr).symm E).val.1 then 0
    else exteriorPhysicalKernel p F g h a hr E y R hR j hj f
  let μ := orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
  have hEach (E : ExteriorAllocation p g n h a) : Integrable (ker E) positiveLengthMeasure ∧
      (∫ y, ker E y ∂positiveLengthMeasure) = ∫ y, ker E y ∂μ := by
    unfold ker
    split_ifs
    · exact ⟨integrable_zero _ _ _, by simp⟩
    · exact actual_exterior_integral_unboxed p W0 S F hF T g h a hr hg
        R hR j hj hLarge f hBudget E
  have he : (fun y => nonleadingExteriorKernel p g n h a hr F y R hR j hj f) =
      fun y => (∑ E, ker E y) / cuspVolume G g n := by
    funext y
    exact original_nonleading_kernel_eq_sum p g n h a hr F y R hR j hj f
  have hi : Integrable (fun y => ∑ E, ker E y) positiveLengthMeasure :=
    integrable_finsetSum _ (fun E _ => (hEach E).1)
  constructor
  · rw [he]
    exact hi.div_const _
  · unfold nonleadingPatternIntegral
    rw [he, integral_div, integral_div,
      integral_finsetSum _ (fun E _ => (hEach E).1)]
    have hi' (E : ExteriorAllocation p g n h a) : Integrable (ker E) μ :=
      (hEach E).1.integrableOn
    rw [integral_finsetSum _ (fun E _ => hi' E)]
    exact congrArg (fun r : ℝ => r / cuspVolume G g n)
      (Finset.sum_congr rfl (fun E _ => (hEach E).2))

/-- Exact leading root-pattern integral from the complementary genus filter. -/
def leadingPatternIntegral {k : ℕ} (p : SlotPattern k)
    (g n h a : ℕ) (hr : WP.Stable h (a+k))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) : ℝ :=
  ∫ y, leadingExteriorKernel p g n h a hr F y R hR j hj f ∂positiveLengthMeasure

include hF in
theorem original_pattern_integral_partition
    (T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (hg : WP.Stable g n)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (hLarge : rootCap R j+2 < g)
    {k : ℕ} (p : SlotPattern k) (h a : ℕ) (hr : WP.Stable h (a+k))
    (hBudget : 2*h+a+k ≤ rootCap R j+2) (f : BorelWindowTest R j) :
    literalPatternIntegral (n := n) p F g h a hr R hR j hj f =
      leadingPatternIntegral F p g n h a hr R hR j hj f +
      nonleadingPatternIntegral F p g n h a hr R hR j hj f := by
  have hFull := (literal_pattern_integral_unboxed W0 S F hF T g n hg R hR j hj hLarge
    p h a hr hBudget f).1
  have hNon := (original_nonleading_pattern_unboxed W0 S F hF T g n hg R hR j hj hLarge
    p h a hr hBudget f).1
  have he : (fun y => literalExteriorKernel (n := n) p F g h a hr y R hR j hj f) =
      (fun y => leadingExteriorKernel p g n h a hr F y R hR j hj f +
        nonleadingExteriorKernel p g n h a hr F y R hR j hj f) := by
    funext y
    exact original_exterior_kernel_partition p g n h a hr F y R hR j hj f
  have hLead : Integrable (fun y => leadingExteriorKernel p g n h a hr F y R hR j hj f)
      positiveLengthMeasure := by
    apply (hFull.sub hNon).congr
    exact Filter.Eventually.of_forall (fun y => by
      change literalExteriorKernel (n := n) p F g h a hr y R hR j hj f -
        nonleadingExteriorKernel p g n h a hr F y R hR j hj f = _
      rw [congrFun he y, add_sub_cancel_right])
  unfold literalPatternIntegral leadingPatternIntegral nonleadingPatternIntegral
  rw [he, ← integral_add hLead hNon]

include hF in
/-- Uniform physical O(1) bound on the exact original nonleading W.7 root
pattern. The bound uses the original signed fibre and measures the full
positive orthant; the constant precedes the choice of Borel test. -/
theorem actual_nonleading_pattern_integral_bound
    (T : MulticurveTopology.{u,v,w,z} G H)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    {k : ℕ} (p : SlotPattern k) (h a : ℕ) (hr : WP.Stable h (a+k))
    (hBudget : 2*h+a+k ≤ rootCap R j+2)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, ∀ (f : BorelWindowTest R j) (K : ℝ),
      0 ≤ K → (∀ t, |f.val t| ≤ K) →
      |nonleadingPatternIntegral F p (gs m) (ns m) h a hr R hR j hj f| ≤ C*K := by
  let W := 4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  let D := skeleton p
  let U : Finset (Fin (Fintype.card (Vertex p))) := {root p}
  have hCard : U.card = 1 := Finset.card_singleton _
  have hRoot : ∀ i ∈ U, WP.Stable ((fun _ => h) i) (D.degree i + (fun _ => a) i) := by
    intro i hi
    have he : i = root p := Finset.mem_singleton.mp hi
    subst i
    simpa only [D, source_root_degree, Nat.add_comm] using hr
  have hCover : ∀ e : Fin (Fintype.card p.Edge),
      D.edgeVertex (e,0) ∈ U ∨ D.edgeVertex (e,1) ∈ U := by
    intro e
    obtain ⟨b,hb⟩ := skeleton_star p e
    fin_cases b
    · exact Or.inl (Finset.mem_singleton.mpr hb)
    · exact Or.inr (Finset.mem_singleton.mpr hb)
  obtain ⟨C1,hC1,hRate⟩ := eventual_nonleading_source_bound (G := G) D
    (skeleton_connected p) U (Or.inl hCard) hCover (fun _ => h) (fun _ => a) hRoot gs ns
    hg lam hlam hd W hW
  obtain ⟨C0,hC0,hBound⟩ := actual_signed_density_error_bound W0 S F hF R hR j hj
  let μ := orderedLengthMeasure (Fintype.card p.Edge) W
  let C := C0*W^(Fintype.card p.Edge)*C1*μ.real univ
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [hRate, hg.eventually_ge_atTop (rootCap R j+3)] with m hm hgLarge
  intro f K hK hTest
  have hLarge : rootCap R j+2 < gs m := by omega
  rw [(original_nonleading_pattern_unboxed W0 S F hF T (gs m) (ns m) (hs m)
    R hR j hj hLarge p h a hr hBudget f).2]
  let Z := fun y : PositiveLengths (Fintype.card p.Edge) =>
    nonleadingKernel (G := G) D U (fun _ => h) (fun _ => a) y.val (g := gs m) (n := ns m) /
      cuspVolume G (gs m) (ns m)
  have hZ : Measurable Z :=
    (measurable_nonleadingKernel (G := G) D U (fun _ => h) (fun _ => a)
      (gs m) (ns m)).div_const _
  have hBox : ∀ y ∈ physicalBox (Fintype.card p.Edge) W, |Z y| ≤ C1 := by
    intro y hy
    have hh := hm y.val (fun e => ⟨(y.property e).le,hy e⟩)
    rw [abs_of_nonneg hh.1]
    simpa only [hCard, Nat.cast_one, sub_self, zpow_zero, mul_one] using hh.2
  have hEq : (fun y => nonleadingExteriorKernel p (gs m) (ns m) h a hr F y R hR j hj f) =
      fun y =>
        (sourceWPIntegral F h a k hr (sourceRootLengths p y).val (sourceRootLengths p y).property
          R hR j hj f / wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val)) *
        (∏ e, y.val e) * Z y := by
    funext y
    exact original_nonleading_density_eq p (gs m) (ns m) h a hr F y R hR j hj f
  rw [hEq]
  have hEst := (hBound k p h a hr hBudget f K hK hTest C1 Z hC1.le hZ hBox).2
  exact hEst.trans_eq (by dsimp only [C, μ, W]; ring)

end WP.V5.Local.FiniteDensityLaw
