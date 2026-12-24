import Papers.WP.Proof.Local.SourceWPOuterAssembly.Source
import Papers.WP.Proof.Local.SphereCapBoxLimit.Profile
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Mean
import Papers.WP.Proof.Local.FixedGenusAHFirstMean.Kernel
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Uniform

/-! The original spherical fixed-genus signed WP mean and the same critical
model as the infinite-density limit. Both are on the same physical boxes. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.SphereFamily
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.Spectral
open WP.V5.OuterAssembly WP.V5.ExteriorSource WP.V5.SourceLabels WP.V5.RootFunctional
open WP.V5.SourceSlotRealization WP.V5.RootRegularity WP.V5.CompleteMean
open WP.V5.NativeRootBudget WP.V5.Stage1.RootedGenus WP.V5.SourceUnbox

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0) (F : FibreFamily G)
  (hF : ∀ (a b : ℕ) (st : WP.Stable a b) (L : Fin b → ℝ) (hL : ∀ i, 0 ≤ L i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
    F a b st L hL R hR j hj f ((S.typeSource a b st).toOriginal L hL (toModuli rho)) =
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData a b st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
private theorem original_boxed_pattern_integral {k : ℕ} (p : SlotPattern k)
    (g n h a : ℕ) (st : WP.Stable h (a+k)) (R : ℝ) (hR : 0 ≤ R)
    (j : ℕ) (hj : 0 < j) (hBudget : 2*h+a+k ≤ rootCap R j+2) (f : BorelWindowTest R j) :
    let mu := orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
    Integrable (fun y => literalExteriorKernel (n := n) p F g h a st y R hR j hj f) mu ∧
    (∫ y, literalExteriorKernel (n := n) p F g h a st y R hR j hj f ∂mu) =
      exteriorPatternIntegral (n := n) F g p h a st R hR j hj f / cuspVolume G g n := by
  let _ : Finite (ExteriorAllocation p g n h a) := finiteExteriorAllocation p g n h a st
  let _ : Fintype (ExteriorAllocation p g n h a) := Fintype.ofFinite _
  let mu := orderedLengthMeasure (Fintype.card p.Edge) (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))
  have hTerm (E : ExteriorAllocation p g n h a) :
      Integrable (fun y => exteriorPhysicalKernel p F g h a st E y R hR j hj f) mu :=
    actual_exterior_term_integrable_all_signatures W0 S F hF g R hR j hj f p h a st hBudget E
  have hI := integrable_finsetSum Finset.univ (fun E _ => hTerm E)
  have he (y : PositiveLengths (Fintype.card p.Edge)) := literal_kernel_eq_sum (n := n) p F g h a st y R hR j hj f
  refine ⟨(hI.div_const _).congr (Eventually.of_forall (fun y => (he y).symm)),?_⟩
  rw [integral_congr_ae (Eventually.of_forall he), integral_div, integral_finsetSum Finset.univ (fun E _ => hTerm E)]
  rfl

include hF in
/-- All original spherical allocations for one slot pattern converge to the
same critical pattern integral, uniformly against all unit Borel tests. -/
theorem actual_sphere_boxed_pattern_uniform_w7 {k : ℕ} (p : SlotPattern k)
    (h a : ℕ) (st : WP.Stable h (a+k)) (R : ℝ) (hR : 0 ≤ R)
    (j : ℕ) (hj : 0 < j) (hBudget : 2*h+a+k ≤ rootCap R j+2) :
    TendstoUniformlyOn
      (fun (n : ℕ) (f : BorelWindowTest R j) =>
        exteriorPatternIntegral (n := n) F 0 p h a st R hR j hj f / cuspVolume G 0 n / (n:ℝ))
      (criticalPatternIntegral F p h a st R hR j hj) atTop {f | ∀ t, |f.val t| ≤ 1} := by
  let W := 4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
  let mu := orderedLengthMeasure (Fintype.card p.Edge) W
  let Kn (n : ℕ) (y : PositiveLengths (Fintype.card p.Edge)) :=
    (jointKernel P G (skeleton p) {root p} (fun _ => h) (fun _ => a) 0 n y.val / cuspVolume G 0 n) / (n:ℝ)
  let K (y : PositiveLengths (Fintype.card p.Edge)) :=
    criticalModel P G (skeleton p) {root p} (fun _ => h) (fun _ => a) y.val
  let Num (f : BorelWindowTest R j) (y : PositiveLengths (Fintype.card p.Edge)) :=
    (sourceWPIntegral F h a k st (sourceRootLengths p y).val (sourceRootLengths p y).property R hR j hj f /
      wpVolume G h (a+k) (carrierBoundaryLengths a (sourceRootLengths p y).val))*(∏ e,y.val e)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hKn (n : ℕ) : Measurable (Kn n) :=
    ((measurable_jointKernel (G := G) (skeleton p) {root p} (fun _ => h) (fun _ => a) 0 n).div_const _).div_const _
  have hK : Measurable K := WP.V5.FixedAHMean.measurable_actual_critical_pattern_model p h a st
  have hLim := WP.V5.FixedAHMean.actual_pattern_fixed_genus_kernel_uniform (G := G) p h a st 0 W hW
  obtain ⟨_B,_hB,hI⟩ := critical_pattern_integrable_bound W0 S F hF R hR j hj p h a st hBudget
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon heps
  obtain ⟨N,hN⟩ := actual_signed_root_uniform_transfer W0 S F hF R hR j hj p h a st hBudget
    Kn K hKn hK hLim (epsilon/2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  intro f hf
  have hPre := original_boxed_pattern_integral W0 S F hF p 0 n h a st R hR j hj hBudget f
  have he (y : PositiveLengths (Fintype.card p.Edge)) :
      literalExteriorKernel (n := n) p F 0 h a st y R hR j hj f/(n:ℝ) = Num f y * Kn n y := by
    simpa only [Num,Kn,rootIntegralAt,sourceRootLengths] using
      original_signed_density_div_cusps p F 0 h a st y R hR j hj f (n := n)
  have hIN : Integrable (fun y => Num f y * Kn n y) mu :=
    (hPre.1.div_const _).congr (Eventually.of_forall he)
  have hIC : Integrable (fun y => Num f y * K y) mu := (hI f hf).1
  have herr := hN n hn f hf
  change |∫ y, Num f y * (Kn n y-K y) ∂mu| ≤ epsilon/2 at herr
  have hDiff : (fun y => Num f y * (Kn n y - K y)) =
      (fun y => Num f y * Kn n y - Num f y * K y) := by
    funext y
    ring
  rw [hDiff, integral_sub hIN hIC, integral_congr_ae (Eventually.of_forall (fun y => (he y).symm)),
    integral_div,hPre.2] at herr
  exact lt_of_le_of_lt (by simpa only [Real.dist_eq,abs_sub_comm,criticalPatternIntegral,Num,K,mu,W] using herr)
    (by linarith)

private theorem uniform_constant {T : Type*} (A : Set T) (f : T → ℝ) :
    TendstoUniformlyOn (fun _ : ℕ => f) f atTop A := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon heps
  exact Eventually.of_forall (fun _ _ _ => by simpa using heps)

private theorem uniform_finite_sum {T I : Type*} [Fintype I]
    (A : Set T) (f : I → ℕ → T → ℝ) (L : I → T → ℝ)
    (h : ∀ i, TendstoUniformlyOn (f i) (L i) atTop A) :
    TendstoUniformlyOn (fun n t => ∑ i, f i n t) (fun t => ∑ i, L i t) atTop A := by
  classical
  let s : Finset I := Finset.univ
  change TendstoUniformlyOn (fun n t => ∑ i ∈ s, f i n t) (fun t => ∑ i ∈ s, L i t) atTop A
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using uniform_constant A (fun _ => 0)
  | insert i s hs hi =>
    have ha := (h i).add hi
    change TendstoUniformlyOn (fun n t => f i n t+∑ b ∈ s, f b n t)
      (fun t => L i t+∑ b ∈ s, L b t) atTop A at ha
    simpa only [Finset.sum_insert hs] using ha

include hF in
/-- All spherical patterns and genuine cusp allocations, with their exact
slot multiplicities, converge to the same critical full functional. -/
theorem actual_sphere_boxed_formula_uniform_w7 (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) :
    TendstoUniformlyOn
      (fun (n : ℕ) (f : BorelWindowTest R j) =>
        boxedExteriorFormula (n := n) F 0 R hR j hj f / cuspVolume G 0 n / (n:ℝ))
      (criticalFullFormula F R hR j hj) atTop {f | ∀ t, |f.val t| ≤ 1} := by
  unfold boxedExteriorFormula criticalFullFormula
  simp_rw [Finset.sum_div, mul_div_assoc]
  apply uniform_finite_sum
  intro k
  apply Real.uniformContinuous_const_mul.comp_tendstoUniformlyOn
  simp_rw [Finset.sum_div]
  apply uniform_finite_sum
  intro h
  apply uniform_finite_sum
  intro a
  by_cases hBudget : 2*h.val+a.val+k.val ≤ rootCap R j+2
  · simp only [ite_eq_left hBudget]
    simp_rw [Finset.sum_div]
    have he : (fun f => ∑ p : FullSlotPattern k.val,if hb : p.blocks.Nonempty then
          if hst : WP.Stable h.val (a.val+k.val) then
            criticalPatternIntegral F (p.exterior hb) h.val a.val hst R hR j hj f else 0 else 0) =
        (fun f => ∑ p : SlotPattern k.val,if hst : WP.Stable h.val (a.val+k.val) then
          criticalPatternIntegral F p h.val a.val hst R hR j hj f else 0) := by
      funext f
      exact FullSlotPattern.sum_complete_eq_exterior (fun p : SlotPattern k.val =>
        if hst : WP.Stable h.val (a.val+k.val) then
          criticalPatternIntegral F p h.val a.val hst R hR j hj f else 0)
    rw [he]
    apply uniform_finite_sum
    intro p
    by_cases hst : WP.Stable h.val (a.val+k.val)
    · simpa only [dite_eq_left hst] using
        actual_sphere_boxed_pattern_uniform_w7 W0 S F hF p h.val a.val hst R hR j hj hBudget
    · simpa only [dite_eq_right hst, zero_div] using
        uniform_constant {f : BorelWindowTest R j | ∀ t, |f.val t| ≤ 1} (fun _ => 0)
  · simpa only [ite_eq_right hBudget, zero_div] using
      uniform_constant {f : BorelWindowTest R j | ∀ t, |f.val t| ≤ 1} (fun _ => 0)

include hF in
/-- Original nonannular term of the finite-sphere arm of W.7, with
physical area 2π(n−1) for the actual source in M_{0,n+1}. -/
theorem actual_sphere_source_nonannular_uniform_w7 (T : MulticurveTopology.{0,v,w,z} G H)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ hs : WP.Stable 0 (n+1),
      ∀ f : BorelWindowTest R j, (∀ t, |f.val t| ≤ 1) →
      |(∫ X, WP.V5.OuterSigned.sourceSigned (A.model 0 (n+1) X) (hc 0 (n+1) X)
        (SB.regularity 0 (n+1) hs X) R j (extendWindowTest f.val) ∂wpProbability G 0 (n+1)) /
        (2*Real.pi*((n:ℝ)-1)) - (1/(2*Real.pi))*criticalFullFormula F R hR j hj f| ≤ ε := by
  have hf : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ f : BorelWindowTest R j,
      (∀ t, |f.val t| ≤ 1) →
      |boxedExteriorFormula (n := m) F 0 R hR j hj f / cuspVolume G 0 m / (m:ℝ) -
        criticalFullFormula F R hR j hj f| ≤ ε := by
    intro ε he
    have hu := Metric.tendstoUniformlyOn_iff.mp
      (actual_sphere_boxed_formula_uniform_w7 W0 S F hF R hR j hj) ε he
    exact eventually_atTop.mp (hu.mono (fun m hm f hf => by
      simpa only [Real.dist_eq,abs_sub_comm] using (hm f hf).le))
  obtain ⟨C,hC,hB⟩ := critical_full_bounded W0 S F hF R hR j hj
  intro ε he
  obtain ⟨N,hN⟩ := WP.V5.FiniteMean.uniform_scalar_rescale
    (fun f : BorelWindowTest R j => ∀ t, |f.val t| ≤ 1) _ _ hf C hC hB
    (fun m : ℕ => (m:ℝ)/(2*Real.pi*((m:ℝ)-2))) (1/(2*Real.pi))
    WP.V5.Stage1.SphereLimit.ambient_sphere_scale_tendsto ε he
  filter_upwards [eventually_ge_atTop (max N (rootCap R j+2))] with n hn
  intro hs f htest
  have hLarge : rootCap R j+2 < n+1 := by omega
  have hN' := hN (n+1) (by omega) f htest
  rw [original_probability_boxed_exterior_formula_large_cusps W0 S F hF T 0 (n+1) hs R hR j hj hLarge f]
  have hn0 : ((n+1:ℕ):ℝ) ≠ 0 := by positivity
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1<n by omega)
  have hA0 : 2*Real.pi*((n:ℝ)-1) ≠ 0 := by positivity
  have heq : ((n+1:ℕ):ℝ)/(2*Real.pi*(((n+1:ℕ):ℝ)-2)) *
      (boxedExteriorFormula (n := n+1) F 0 R hR j hj f / cuspVolume G 0 (n+1) / ((n+1:ℕ):ℝ)) =
      boxedExteriorFormula (n := n+1) F 0 R hR j hj f / cuspVolume G 0 (n+1) /
        (2*Real.pi*((n:ℝ)-1)) := by
    rw [show ((n+1:ℕ):ℝ)-2 = (n:ℝ)-1 by push_cast; ring]
    generalize boxedExteriorFormula (n := n+1) F 0 R hR j hj f / cuspVolume G 0 (n+1) = q
    field_simp [hn0,hA0]
  rwa [heq] at hN'

end WP.V5.Local.SphereFamily
