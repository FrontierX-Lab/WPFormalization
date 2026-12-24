import Papers.WP.Proof.Local.TwoRootOriginalNonleading.RankCatalogue
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Rate
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Source
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.SourceCatalogueIntegral
import Papers.WP.Proof.Local.GlobalDisjointPairWP.SourceLabels
import Papers.WP.Proof.Local.RawRootedFibre.Producer

/-! Actual original catalogue bound at fixed two root-degrees. It uses
ONE true cut classification/index normalization, not a coarse orbit count. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
namespace WP.V5.Stage1.PairKernelLimit
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport
open WP.V5.Stage1.JointMatching WP.V5.Stage1.PooledPair WP.V5.Stage1.JointPositiveKernel
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n→ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho))=
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

open WP.V5.Stage1.GlobalPairWP WP.V5.Stage1.PairSourceWeight WP.V5.CutEdgeReindex
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.LeadingLimit
include hF in
/-- The ORIGINAL actual source disjoint-pair observable is bounded by ONE
finite family of actual independent kernels. Original r!/source-index
normalization is consumed exactly once, before the finite type fold. -/
theorem original_nonleading_disjoint_window_integral_le_kernels
    (T : MulticurveTopology.{u,v,w,z} G H) (g n : ℕ) (hs : WP.Stable g n)
    (R S : ℝ) (hR : 0≤R) (hS : 0≤S) (j k : ℕ) (hj : 0<j) (hk : 0<k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (hLarge : 2*(DisjointSourceWindow.pairRootCap R S j k+2)<g) :
    Measurable (originalWPNonleadingDisjointWindowSum A hcA (hstable := hs) W0 R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a))) ∧
    (∫⁻X,originalWPNonleadingDisjointWindowSum A hcA (hstable := hs) W0 R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂G.wpMeasure g n (fun _=>0))≤
      ∑k1∈Finset.range (DisjointSourceWindow.pairRootCap R S j k+3),
        ∑k2∈Finset.range (DisjointSourceWindow.pairRootCap R S j k+3),
          ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
            ∑p : SlotPattern (k1+k2),
              ∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
                (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
                  nonleadingAllocationKernel F g (DisjointSourceWindow.pairRootCap R S j k) p a
                    (Equiv.refl _) x R S hR hS j k hj hk f q)*∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict
                    (physicalBox (Fintype.card (SlotPattern.Edge p))
                      (DisjointSourceWindow.pairCurveWindow R S j k)):=by
  have hg : 4<g:=by omega
  have h11 : (g,n)≠(1,1):=by intro he; have hh := congrArg Prod.fst he; change g=1 at hh; omega
  have h20 : (g,n)≠(2,0):=by intro he; have hh := congrArg Prod.fst he; change g=2 at hh; omega
  have hLabels : SourceLabelsAgree A hcA (sourceCuspEquiv W0 g n hs) W0 hs :=
    fun X i => sourceCuspEquiv_labels W0 g n hs X i
  obtain ⟨hm,he⟩ := original_nonleading_disjoint_window_wp_formula A T hcA
    (sourceCuspEquiv W0 g n hs) hs W0 S0 hLabels h11 h20 R S j k _ (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
      _ (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
  refine ⟨hm,he.trans_le ?_⟩
  simpa only [MulticurveTopology.coefficient,physicalBox] using
    original_nonleading_catalogue_rank_sum_le_kernels W0 S0 F hF T g n
      (DisjointSourceWindow.pairRootCap R S j k) hLarge
        (DisjointSourceWindow.pairCurveWindow R S j k) R S hR hS j k hj hk f q

open WP.V5.Stage1.PairKernelFold WP.V5.OuterAssembly WP.V5.RootRegularity
open WP.V5.Local.FiniteDensityLaw WP.V5.CoefficientsVolume

include S0 in
/-- W.4(ii) on the actual original two-root source: the full nonleading
window contribution has uniformly `O(g)` expectation, before division by
physical area squared. Both sup bounds are quantified after the constant. -/
theorem original_two_root_nonleading_wp_rate (T : MulticurveTopology.{u,v,w,z} G H)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (gs ns : ℕ → ℕ) (hs : ∀ m, WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k) (K Q : ℝ),
        0 ≤ K → 0 ≤ Q → (∀ t, |f.val t| ≤ K) → (∀ t, |q.val t| ≤ Q) →
        let N := originalWPNonleadingDisjointWindowSum A hcA (hstable := hs m) W0 R S j k
          (fun y => ENNReal.ofReal (extendWindowTest f.val y))
          (fun y => ENNReal.ofReal (extendWindowTest q.val y))
        Measurable N ∧ (∫⁻ X, N X ∂wpProbability G (gs m) (ns m)) ≤
          ENNReal.ofReal (C * (gs m : ℝ) * K * Q) := by
  obtain ⟨Factual, hActual, _⟩ := exists_unique_actual_fibre_family W0 S0
  have hConcrete a b st L hL R0 hR0 j0 hj0 f rho :=
    (hActual.1 a b st L hL R0 hR0 j0 hj0 f rho).2.2
  let M := DisjointSourceWindow.pairRootCap R S j k
  let W := DisjointSourceWindow.pairCurveWindow R S j k
  have hW : 0 ≤ W := by
    unfold W DisjointSourceWindow.pairCurveWindow
    exact le_max_of_le_left (by positivity)
  let I := Σ a : Fin (M+3), Σ b : Fin (M+3), SlotPattern (a.val+b.val)
  have hRate (i : I) := eventual_nonleading_pair_pattern_bound W0 S0 Factual hConcrete
    M i.2.2 R S W hR hS hW j k hj hk gs ns hg lam hlam hd
  choose C hC hRates using hRate
  let r (i : I) := Fintype.card (SlotPattern.Edge i.2.2)
  let mu (i : I) := orderedLengthMeasure (r i) W
  let D (i : I) : ℝ := C i * W^(r i) * (mu i).real univ
  have hD (i : I) : 0 ≤ D i :=
    mul_nonneg (mul_nonneg (hC i) (pow_nonneg hW _)) ENNReal.toReal_nonneg
  let slot (i : I) : ℝ := ((i.1.val.factorial : ℝ) * (i.2.1.val.factorial : ℝ))⁻¹
  have hSlot (i : I) : 0 ≤ slot i := by unfold slot; positivity
  have hSlotNN (i : I) : ENNReal.ofReal (slot i) =
      ((i.1.val.factorial : ℝ≥0∞) * (i.2.1.val.factorial : ℝ≥0∞))⁻¹ := by
    unfold slot
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_mul (by positivity)]
    norm_cast
  let Ctotal := ∑ i : I, slot i * D i
  have hCtotal : 0 ≤ Ctotal := Finset.sum_nonneg (fun i _ => mul_nonneg (hSlot i) (hD i))
  refine ⟨Ctotal, hCtotal, ?_⟩
  have hAll := (eventually_all_finite (I := (univ : Set I)) Set.finite_univ).mpr
    (fun i _ => hRates i)
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  filter_upwards [hAll, hg.eventually_ge_atTop (2*(M+2)+1), hn.eventually_ge_atTop 1] with m hm hgm hnm
  intro f q K Q hK hQ hf hq
  dsimp only
  have hgL : 2*M+4 < gs m := by omega
  have ⟨hmN, hCatalogue⟩ := original_nonleading_disjoint_window_integral_eq_kernels
    W0 S0 Factual hConcrete T (gs m) (ns m) (hs m) R S hR hS j k hj hk f q (by omega)
  refine ⟨hmN, ?_⟩
  let sc := (cuspVolume G (gs m) (ns m))⁻¹
  have hV := actual_cusp_volume_positive P G (gs m) (ns m) (hs m) (show 0 < ns m by omega)
  have hMass : ENNReal.ofReal (cuspVolume G (gs m) (ns m)) =
      G.wpMeasure (gs m) (ns m) (fun _ => 0) univ :=
    ENNReal.ofReal_toReal (G.finite_volume (gs m) (ns m) (fun _ => 0) (hs m) (by simp))
  rw [wpProbability, lintegral_smul_measure, smul_eq_mul, ← hMass, ← ENNReal.ofReal_inv_of_pos hV]
  rw [hCatalogue]
  let term (i : I) (x : PositiveLengths (r i)) : ℝ≥0∞ :=
    (∑' a : (Fin (Fintype.card (Vertex i.2.2)+1) → ℕ) ×
          (Fin (ns m) → Fin (Fintype.card (Vertex i.2.2)+1)),
      nonleadingAllocationKernel Factual (gs m) M i.2.2 a (Equiv.refl _) x R S hR hS j k hj hk f q)
  have hEach (i : I) :
      ENNReal.ofReal sc * (∫⁻ x : PositiveLengths (r i), term i x *
        ∏ e, ENNReal.ofReal (x.val e) ∂mu i) ≤
      ENNReal.ofReal (D i * (gs m : ℝ) * K * Q) := by
    let : IsFiniteMeasure (mu i) := finite_orderedLengthMeasure (r i) W
    have hMeas : ∀ᵐ x ∂mu i, x ∈ physicalBox (r i) W :=
      ae_restrict_mem (measurableSet_physicalBox (r i) W)
    let rate := C i * (gs m : ℝ) * K * Q
    have hRate0 : 0 ≤ rate := by unfold rate; have hi := hC i; positivity
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc
      _ ≤ ∫⁻ _ : PositiveLengths (r i), ENNReal.ofReal (rate * W^(r i)) ∂mu i := by
        apply lintegral_mono_ae
        filter_upwards [hMeas] with x hx
        have hJac : (∏ e, ENNReal.ofReal (x.val e)) ≤ ENNReal.ofReal (W^(r i)) := by
          calc
            _ ≤ ∏ _e : Fin (r i), ENNReal.ofReal W :=
              Finset.prod_le_prod (fun e _ => ENNReal.ofReal_le_ofReal (hx e))
            _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hW]
        rw [← mul_assoc, ENNReal.ofReal_mul hRate0]
        exact mul_le_mul' (hm i (Set.mem_univ i) f q K Q hK hQ hf hq x hx) hJac
      _ = _ := by
        rw [lintegral_const, ← ENNReal.ofReal_toReal (measure_ne_top (mu i) univ),
          ← ENNReal.ofReal_mul (mul_nonneg hRate0 (pow_nonneg hW _))]
        congr 1
        unfold D rate Measure.real
        ring
  have hSum (i : I) :
      ENNReal.ofReal sc * (ENNReal.ofReal (slot i) *
        ∫⁻ x : PositiveLengths (r i), term i x * ∏ e, ENNReal.ofReal (x.val e) ∂mu i) ≤
      ENNReal.ofReal (slot i * D i * (gs m : ℝ) * K * Q) := by
    calc
      _ = ENNReal.ofReal (slot i) * (ENNReal.ofReal sc *
          ∫⁻ x : PositiveLengths (r i), term i x * ∏ e, ENNReal.ofReal (x.val e) ∂mu i) := by ac_rfl
      _ ≤ ENNReal.ofReal (slot i) * ENNReal.ofReal (D i * (gs m : ℝ) * K * Q) :=
        mul_le_mul' le_rfl (hEach i)
      _ = _ := by
        rw [← ENNReal.ofReal_mul (hSlot i)]
        congr 1
        ring
  have hRHS : ENNReal.ofReal (Ctotal * (gs m : ℝ) * K * Q) =
      ∑ i : I, ENNReal.ofReal (slot i * D i * (gs m : ℝ) * K * Q) := by
    unfold Ctotal
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
    intro i _
    have hi := hD i
    have hi' := hSlot i
    positivity
  rw [hRHS]
  dsimp only [I]
  simp only [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  apply Finset.sum_le_sum
  intro p _
  simpa only [M,W,r,mu,term,orderedLengthMeasure,hSlotNN] using hSum ⟨a,b,p⟩

end WP.V5.Stage1.PairKernelLimit
