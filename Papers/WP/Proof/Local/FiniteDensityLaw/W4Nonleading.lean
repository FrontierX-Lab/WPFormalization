import Papers.WP.Proof.Local.TwoRootKernelLimit.Ratios
import Papers.WP.Proof.Combinatorics.LeadingLimit.Complete
import Papers.WP.Proof.Local.ActualCompleteKernelMean.Borel
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Error
import Papers.WP.Proof.Local.RawRootedFibre.Producer
import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Weight
import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Uniform.Nonleading

/-! The quantitative nonleading contribution in revised Proposition W.4,
with the actual one- and two-root WP fibres on the same edge coordinates. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w z t
open Set Filter MeasureTheory
open scoped Topology Classical BigOperators

namespace WP.V5.Local.FiniteDensityLaw
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.V5.GenuineChildCut WP.V5.Spectral WP.V5.RootRegularity WP.V5.OuterAssembly WP.V5.CutEdgeReindex
open WP.V5.Stage1.RootedGenus WP.V5.Stage1.RootedNonleading WP.V5.Stage1.SkeletonSeries
open WP.V5.Stage1.ParentBudget WP.V5.Stage1.LeadingCompact WP.V5.Stage1.LeadingLimit

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {r q : ℕ}

private def componentPositiveLengths (S : CutSkeleton r q) (i : Fin q) (x : PositiveLengths r) :
    PositiveLengths (S.degree i) :=
  ⟨physicalLengths S x.val i, fun j => x.property (sideLab S i j).val.1⟩

private theorem measurable_componentPositiveLengths (S : CutSkeleton r q) (i : Fin q) :
    Measurable (componentPositiveLengths S i) := by
  apply Measurable.subtype_mk
  apply Measurable.of_eval
  intro j
  exact (measurable_pi_apply (sideLab S i j).val.1).comp measurable_subtype_coe

private def sourceRootRatio (F : FibreFamily G) (S : CutSkeleton r q) (U : Finset (Fin q))
    (h d : Fin q → ℕ) (hRoot : ∀ i ∈ U, WP.Stable (h i) (S.degree i+d i))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (f : U → BorelWindowTest R j) (i : U) (x : PositiveLengths r) : ℝ :=
  let L := componentPositiveLengths S i.val x
  let st : WP.Stable (h i.val) (d i.val + S.degree i.val) :=
    by simpa only [Nat.add_comm] using hRoot i.val i.property
  sourceWPIntegral F (h i.val) (d i.val) (S.degree i.val) st L.val L.property R hR j hj (f i) /
    wpVolume G (h i.val) (d i.val + S.degree i.val) (carrierBoundaryLengths (d i.val) L.val)

/-- The signed density of the actual nonleading WP cut allocations, inserting
one signed root ratio in every distinguished component. All roots use the
original same edge variables, including both sides of a shared edge. -/
def signedNonleadingDensity (F : FibreFamily G) (S : CutSkeleton r q) (U : Finset (Fin q))
    (h d : Fin q → ℕ) (hRoot : ∀ i ∈ U, WP.Stable (h i) (S.degree i+d i))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j)
    (f : U → BorelWindowTest R j) (g n : ℕ) (x : PositiveLengths r) : ℝ :=
  (∏ i : U, sourceRootRatio F S U h d hRoot R hR j hj f i x) *
    (nonleadingKernel (G := G) S U h d x.val (g := g) (n := n) / cuspVolume G g n) *
    ∏ e, x.val e

/-- The weighted nonleading density is exactly the sum over the original
selected cut classes, with the same signed root factors and Jacobian. -/
theorem signedNonleadingDensity_eq_original_classes (T : MulticurveTopology.{u,v,w,z} G H)
    (F : FibreFamily G) (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hU : U.Nonempty) (h d : Fin q → ℕ) (hRoot : ∀ i ∈ U, WP.Stable (h i) (S.degree i+d i))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : U → BorelWindowTest R j)
    (g n : ℕ) (hl : 2*genusDeficit r q U h+(Finset.univ \ U).card+16 ≤ g) (x : PositiveLengths r) :
    signedNonleadingDensity F S U h d hRoot R hR j hj f g n x =
      (∏ i : U, sourceRootRatio F S U h d hRoot R hR j hj f i x) *
        ((∑ o ∈ nonleadingClassSet T S U h d (g := g) (n := n), (T.cut o.val).volumeProduct G x.val) /
          cuspVolume G g n) * ∏ e, x.val e := by
  unfold signedNonleadingDensity
  rw [actual_nonleading_class_sum_eq_kernel T S hS U hU h hl d x.val (fun e => (x.property e).le)]

theorem measurable_nonleadingKernel (S : CutSkeleton r q) (U : Finset (Fin q))
    (h d : Fin q → ℕ) (g n : ℕ) :
    Measurable (fun x : PositiveLengths r => nonleadingKernel (G := G) S U h d x.val (g := g) (n := n)) := by
  unfold nonleadingKernel rootCuspKernel
  apply Finset.measurable_sum
  intro gen _
  apply Finset.measurable_sum
  intro sigma _
  split_ifs with hh
  · exact WP.V5.CompleteMean.measurable_cut_volumeProduct (S.cutData gen sigma) hh.1
  · exact measurable_const

theorem eventual_nonleading_source_bound (S : CutSkeleton r q) (hS : S.Connected)
    (U : Finset (Fin q)) (hU : U.card = 1 ∨ U.card = 2)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0) ∈ U ∨ S.edgeVertex (e,1) ∈ U)
    (h d : Fin q → ℕ) (hRoot : ∀ i ∈ U, WP.Stable (h i) (S.degree i+d i))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) (W : ℝ) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ x : Fin r → ℝ, (∀ e, x e ∈ Icc 0 W) →
      0 ≤ nonleadingKernel (G := G) S U h d x (g := gs m) (n := ns m) / cuspVolume G (gs m) (ns m) ∧
      nonleadingKernel (G := G) S U h d x (g := gs m) (n := ns m) / cuspVolume G (gs m) (ns m) ≤
        C*(gs m : ℝ)^((U.card : ℤ)-1) := by
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  obtain ⟨a,b,ha,hb,hcompact⟩ := actual_parent_eventual_compact gs ns hg lam hlam hd
  obtain ⟨c,N,_hc,hN,hbudget⟩ := compact_parent_density_budget a b ha hb
  obtain ⟨C,M,hC,_hM,g0,hbound⟩ := actual_nonleading_kernel_bound P G S hS U hU hCover h d hRoot
    W hW a b N ha hb hN
  refine ⟨C,hC,?_⟩
  filter_upwards [hg.eventually_ge_atTop (max g0 (Nat.ceil M+2)),
    hn.eventually_ge_atTop (max (∑ i ∈ U, d i) (Nat.ceil M+2)),hcompact] with m hgm hnm hxm
  have hg₀ : g0 ≤ gs m := (le_max_left _ _).trans hgm
  have hgM : Nat.ceil M+2 ≤ gs m := (le_max_right _ _).trans hgm
  have hnM : Nat.ceil M+2 ≤ ns m := (le_max_right _ _).trans hnm
  have hn₀ : (∑ i ∈ U, d i) ≤ ns m := (le_max_left _ _).trans hnm
  have hsize : M ≤ min (2*(gs m : ℝ)-1) ((ns m-1 : ℕ) : ℝ) := by
    have hm := Nat.le_ceil M
    have hgR : (Nat.ceil M : ℝ)+2 ≤ gs m := by exact_mod_cast hgM
    refine le_min (by linarith) ?_
    exact hm.trans (by exact_mod_cast (show Nat.ceil M ≤ ns m-1 by omega))
  have hng := (hbudget (gs m) (ns m) (by omega) (by omega) hxm).2
  exact hbound (gs m) (ns m) hg₀ hn₀ hsize hng hxm

section Source

variable {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
    (F : FibreFamily G)
    (hF : ∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
      (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
      (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
      F a b st L hL R hR j hj f ((S0.typeSource a b st).toOriginal L hL (toModuli rho)) =
        WP.V5.ActualSignedFibre.signedFibre
          (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
          R j (extendWindowTest f.val))

include hF in
/-- At a fixed original one- or two-root pattern and bounded complexity,
the actual signed nonleading term of W.4 is integrable and is at most
`C * g^(c-1)` times the product of the original uniform test bounds. The
constant and threshold precede all Borel tests on the distinguished roots. -/
theorem actual_nonleading_signed_weight_rate
    (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q)) (hU : U.card = 1 ∨ U.card = 2)
    (hCover : ∀ e : Fin r, S.edgeVertex (e,0) ∈ U ∨ S.edgeVertex (e,1) ∈ U)
    (h d : Fin q → ℕ) (hRoot : ∀ i ∈ U, WP.Stable (h i) (S.degree i+d i))
    (B : ℕ) (hB : ∀ i ∈ U, 2*h i+d i+S.degree i ≤ B)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (W : ℝ) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop,
      ∀ (f : U → BorelWindowTest R j) (K : U → ℝ), (∀ i, 0 ≤ K i) →
        (∀ i z, |(f i).val z| ≤ K i) →
        let μ := orderedLengthMeasure r W
        let y := signedNonleadingDensity F S U h d hRoot R hR j hj f (gs m) (ns m)
        Integrable y μ ∧ |∫ x, y x ∂μ| ≤ C*(gs m : ℝ)^((U.card : ℤ)-1)*(∏ i, K i) := by
  obtain ⟨A0,hA0,hRootBound⟩ := WP.V5.Stage1.PairKernelLimit.uniform_actual_source_ratio_bound
    W0 S0 F hF R hR j hj B W hW
  obtain ⟨A1,hA1,hKernelBound⟩ := eventual_nonleading_source_bound (G := G) S hS U hU hCover
    h d hRoot gs ns hg lam hlam hd W hW
  let μ := orderedLengthMeasure r W
  let : IsFiniteMeasure μ := finite_orderedLengthMeasure r W
  let C0 := A0^U.card*A1*W^r
  have hC0 : 0 ≤ C0 := by dsimp only [C0]; positivity
  have hμ : 0 ≤ μ.real univ := ENNReal.toReal_nonneg
  let C := 1+C0*μ.real univ
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  filter_upwards [hKernelBound] with m hm
  intro f K hK hf
  let y := signedNonleadingDensity F S U h d hRoot R hR j hj f (gs m) (ns m)
  let Bm := (gs m : ℝ)^((U.card : ℤ)-1)
  let KF := ∏ i, K i
  have hBm : 0 ≤ Bm := zpow_nonneg (Nat.cast_nonneg _) _
  have hKF : 0 ≤ KF := Finset.prod_nonneg (fun i _ => hK i)
  have hrMeas (i : U) : Measurable (sourceRootRatio F S U h d hRoot R hR j hj f i) := by
    let st : WP.Stable (h i.val) (d i.val+S.degree i.val) :=
      by simpa only [Nat.add_comm] using hRoot i.val i.property
    exact ((measurable_sourceWPIntegral W0 S0 F hF (h i.val) (d i.val) (S.degree i.val) st
      R hR j hj (f i)).div (measurable_root_volume (G := G) (h i.val) (d i.val) (S.degree i.val) st)).comp
        (measurable_componentPositiveLengths S i.val)
  have hMeas : Measurable y := by
    unfold y signedNonleadingDensity
    refine ((Finset.measurable_prod _ (fun i _ => hrMeas i)).mul
      ((measurable_nonleadingKernel (G := G) S U h d _ _).div_const _)).mul ?_
    apply Finset.measurable_prod
    intro e _
    exact (measurable_pi_apply e).comp measurable_subtype_coe
  have hNorm : ∀ᵐ x ∂μ, ‖y x‖ ≤ C0*Bm*KF := by
    have hmem : ∀ᵐ x ∂μ, x ∈ physicalBox r W :=
      ae_restrict_mem (measurableSet_physicalBox r W)
    filter_upwards [hmem] with x hx
    have hFibre (i : U) : |sourceRootRatio F S U h d hRoot R hR j hj f i x| ≤ A0*K i := by
      have st : WP.Stable (h i.val) (d i.val+S.degree i.val) :=
        by simpa only [Nat.add_comm] using hRoot i.val i.property
      exact hRootBound _ _ _ st (hB i.val i.property) _
        (componentPositiveLengths S i.val x).property (fun e => hx (sideLab S i.val e).val.1)
          (f i) (K i) (hK i) (hf i)
    have hRoots : |∏ i : U, sourceRootRatio F S U h d hRoot R hR j hj f i x| ≤ A0^U.card*KF := by
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ i : U, A0*K i := Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hFibre i)
        _ = _ := by simp [Finset.prod_mul_distrib, KF]
    obtain ⟨hKn,hKb⟩ := hm x.val (fun e => ⟨(x.property e).le,hx e⟩)
    have hJac0 : 0 ≤ ∏ e, x.val e := Finset.prod_nonneg (fun e _ => (x.property e).le)
    have hJac : (∏ e, x.val e) ≤ W^r := by
      calc
        _ ≤ ∏ _e : Fin r, W := Finset.prod_le_prod₀ (fun e _ => (x.property e).le) (fun e _ => hx e)
        _ = _ := by simp
    rw [Real.norm_eq_abs]
    unfold y signedNonleadingDensity
    rw [abs_mul, abs_mul, abs_of_nonneg hKn, abs_of_nonneg hJac0]
    calc
      _ ≤ ((A0^U.card*KF)*(A1*Bm))*W^r :=
        mul_le_mul (mul_le_mul hRoots hKb hKn (by positivity)) hJac hJac0 (by positivity)
      _ = _ := by dsimp only [C0]; ring
  have hIntegrable : Integrable y μ :=
    (integrable_const (C0*Bm*KF)).mono' hMeas.aestronglyMeasurable hNorm
  refine ⟨hIntegrable,?_⟩
  calc
    _ ≤ (C0*Bm*KF)*μ.real univ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const hNorm
    _ = (C0*μ.real univ)*Bm*KF := by ring
    _ ≤ C*Bm*KF := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hBm) hKF

end Source

/-- One original signed WP fibre family gives the sum of absolute nonleading
contributions for every fixed finite source catalogue. The common test bound
enters to the power of the number of distinguished roots. -/
theorem exists_actual_nonleading_signed_finite_family_rate
    {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0) :
    ∃ F : FibreFamily G,
      (∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
        (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
        (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
        F a b st L hL R hR j hj f ((S0.typeSource a b st).toOriginal L hL (toModuli rho)) =
          WP.V5.ActualSignedFibre.signedFibre
            (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
            R j (extendWindowTest f.val)) ∧
      ∀ (ι : Type t) [Fintype ι]
          {rr qq : ι → ℕ} (S : ∀ i, CutSkeleton (rr i) (qq i)) (_hS : ∀ i, (S i).Connected)
          (U : ∀ i, Finset (Fin (qq i))) (c : ℕ) (_hc : c = 1 ∨ c = 2) (_hCard : ∀ i, (U i).card = c)
          (_hCover : ∀ i e, (S i).edgeVertex (e,0) ∈ U i ∨ (S i).edgeVertex (e,1) ∈ U i)
          (h d : ∀ i, Fin (qq i) → ℕ)
          (hRoot : ∀ i b, b ∈ U i → WP.Stable (h i b) ((S i).degree b+d i b))
          (B : ℕ) (_hB : ∀ i b, b ∈ U i → 2*h i b+d i b+(S i).degree b ≤ B)
          (gs ns : ℕ → ℕ) (_hg : Tendsto gs atTop atTop) (lam : ℝ) (_hlam : 0 < lam)
          (_hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam))
          (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (W : ℝ) (_hW : 0 ≤ W),
          ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop,
            ∀ (f : ∀ i, U i → BorelWindowTest R j) (K : ℝ), 0 ≤ K →
              (∀ i b x, |(f i b).val x| ≤ K) →
              let μ (i : ι) := orderedLengthMeasure (rr i) W
              let y (i : ι) := signedNonleadingDensity F (S i) (U i) (h i) (d i) (hRoot i)
                R hR j hj (f i) (gs m) (ns m)
              (∀ i, Integrable (y i) (μ i)) ∧
                (∑ i, |∫ x, y i x ∂μ i|) ≤ C*(gs m : ℝ)^((c : ℤ)-1)*K^c := by
  obtain ⟨F,hActual,_⟩ := exists_unique_actual_fibre_family W0 S0
  have hF := fun a b st L hL R hR j hj f rho => (hActual.1 a b st L hL R hR j hj f rho).2.2
  refine ⟨F,hF,?_⟩
  intro ι _ rr qq S hS U c hc hCard hCover h d hRoot B hB gs ns hg lam hlam hd R hR j hj W hW
  have hc' (i : ι) : (U i).card = 1 ∨ (U i).card = 2 := by simpa only [hCard i] using hc
  choose C hC hBound using fun i : ι => actual_nonleading_signed_weight_rate W0 S0 F hF
    (S i) (hS i) (U i) (hc' i) (hCover i) (h i) (d i) (hRoot i) B (hB i)
    gs ns hg lam hlam hd R hR j hj W hW
  have hAll := (eventually_all_finite (I := (univ : Set ι)) Set.finite_univ).mpr
    (fun i _ => hBound i)
  have hSum0 : 0 ≤ ∑ i, C i := Finset.sum_nonneg (fun i _ => (hC i).le)
  refine ⟨1+∑ i, C i, by linarith, ?_⟩
  filter_upwards [hAll] with m hm
  intro f K hK hf
  have hh (i : ι) := hm i (Set.mem_univ i) (f i) (fun _ => K) (fun _ => hK) (hf i)
  refine ⟨fun i => (hh i).1,?_⟩
  calc
    _ ≤ ∑ i, C i*(gs m : ℝ)^((c : ℤ)-1)*K^c := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [hCard i, Finset.prod_const, Finset.card_univ, Fintype.card_coe] using (hh i).2
    _ = (∑ i, C i)*(gs m : ℝ)^((c : ℤ)-1)*K^c := by rw [Finset.sum_mul, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (zpow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg hK _)



open WP.V5.AnnularMean WP.V5.Local.AnnularBorel WP.V5.Stage1.AnnularBound
  WP.V5.Stage1.CyclicModels

/-- Both nonleading annular subclasses of W.4 on the original WP source,
with its exact primitive cyclic root fibre and the respective constant and
inverse-genus rates. -/
theorem actual_nonleading_annular_wp_rates (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      ∀ (j : ℕ), 0 < j → ∀ f : BorelWindowTest R j, ∀ K : ℝ, 0 ≤ K →
        (∀ t, |f.val t| ≤ K) →
        let w := annularWeight R j f.val
        let A (X : G.Moduli g n (fun _ => 0)) := WP.V5.Stage1.NonseparatingMean.curveSum T X R w
        let B (X : G.Moduli g n (fun _ => 0)) := WP.V5.Stage1.PositiveSeparatingMean.curveSum T X R w
        Integrable A (wpProbability G g n) ∧ Integrable B (wpProbability G g n) ∧
          (∫ X, |A X| ∂wpProbability G g n) ≤ C₀*K ∧
          (∫ X, |B X| ∂wpProbability G g n) ≤ C₁*K/(g : ℝ) := by
  obtain ⟨M,hM,hRange⟩ := uniform_borel_small_order_window_fibres R
  obtain ⟨N₀,hN₀⟩ := WP.V5.Stage1.NonseparatingMean.weighted_mean_uniform_upper T MI
  obtain ⟨D,hD,N₁,hN₁⟩ := WP.V5.Stage1.PositiveSeparatingMean.weighted_mean_uniform_inverse_genus T MI
  let C₀ := M*(Real.exp R*R^2)
  let C₁ := M*(Real.exp R*(R^2/2)*D)
  refine ⟨C₀,C₁,by dsimp only [C₀]; positivity, by dsimp only [C₁]; positivity,max N₀ N₁,?_⟩
  intro g hg n j hj f K hK hf
  have hWeight (L : ℝ) : |annularWeight R j f.val L| ≤ M*K := by
    by_cases hL : 0 < L
    · rw [annularWeight_pos R j f.val L hL]
      by_cases hs : j ≤ 2
      · have hc : j=1 ∨ j=2 := by omega
        simpa only [max_eq_left hK] using (hRange j hc f.val f.property.1 K hf).2.2 ⟨L,hL⟩
      · rw [(window_fibres_vanish_above_two L hL R j (by omega) f.val).2, abs_zero]
        positivity
    · rw [annularWeight_nonpos R j f.val L (le_of_not_gt hL), abs_zero]
      positivity
  have hm := measurable_annularWeight R j hj f.val f.property.1 K hf
  have h₀ := hN₀ g ((le_max_left _ _).trans hg) n R hR _ hm (M*K) (fun t _ => hWeight t)
  have h₁ := hN₁ g ((le_max_right _ _).trans hg) n R hR _ hm (M*K) (fun t _ => hWeight t)
  refine ⟨h₀.1,h₁.1,?_ ,?_⟩
  · convert h₀.2 using 1
    dsimp only [C₀]
    ring
  · convert h₁.2 using 1
    dsimp only [C₁]
    ring

end WP.V5.Local.FiniteDensityLaw
