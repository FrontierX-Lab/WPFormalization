import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedEndpoint
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Error
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Integrate the original signed endpoint limit on the physical box. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators Topology

namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairTypedOuter WP.V5.Stage1.PairSigned
open WP.V5.Stage1.PairSignedKernel WP.V5.Stage1.RootedGenus WP.V5.Spectral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.SkeletonSeries WP.Task2.CoefficientsWindows
open WP.V5.Local.SphereFamily WP.V5.Stage1.PairKernelLimit WP.V5.RootRegularity


private theorem integral_tendsto_on_finite_box {Y : Type*} [MeasurableSpace Y]
    (ν : Measure Y) (s : Set Y) [IsFiniteMeasure (ν.restrict s)] (hs : MeasurableSet s)
    (K : ℕ → Y → ℝ) (L : Y → ℝ) (hU : TendstoUniformlyOn K L atTop s)
    (hF : ∀ᶠ i in atTop, Integrable (K i) (ν.restrict s)) :
    Tendsto (fun i => ∫ y, K i y ∂(ν.restrict s)) atTop
      (𝓝 (∫ y, L y ∂(ν.restrict s))) := by
  have hGood := Metric.tendstoUniformlyOn_iff.mp hU 1 zero_lt_one
  obtain ⟨i0,hi0,hif⟩ := (hGood.and hF).exists
  have hClose (i : ℕ) (hi : ∀ y ∈ s, dist (L y) (K i y) < 1) (y) (hy : y ∈ s) :
      ‖K i y-L y‖ ≤ 1 := by
    rw [norm_sub_rev (K i y) (L y), ← dist_eq_norm]
    exact (hi y hy).le
  have hA := ae_restrict_mem (μ := ν) hs
  apply tendsto_integral_filter_of_dominated_convergence (fun y => ‖K i0 y‖+2)
  · exact hF.mono fun i hi => hi.aestronglyMeasurable
  · filter_upwards [hGood] with i hi
    filter_upwards [hA] with y hy
    have h1 := hClose i hi y hy
    have h2 := hClose i0 hi0 y hy
    have ht : ‖K i y‖ ≤ ‖K i y-L y‖+‖L y-K i0 y‖+‖K i0 y‖ := by
      calc
        _ = ‖((K i y-L y)+(L y-K i0 y))+K i0 y‖ := by congr 1; ring
        _ ≤ ‖(K i y-L y)+(L y-K i0 y)‖+‖K i0 y‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
    rw [norm_sub_rev (L y) (K i0 y)] at ht
    linarith only [ht,h1,h2]
  · exact hif.norm.add (integrable_const _)
  · exact hA.mono fun _ hy => hU.tendsto_at hy

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
      (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
      (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))


include hF in
/-- Both genuine signed integrals keep the same restricted twist-length
measure. The original absolute signed series supplies integrability of
each prelimit, and the uniform kernel limit controls the original test. -/
theorem actual_printed_signed_exterior_dense_integral
    (cutTopology : MulticurveTopology.{u,v,w,z} G H) {k1 k2 : ℕ}
    (p : SlotPattern (k1+k2)) (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let L0 := fun y : PositiveLengths (Fintype.card p.Edge) =>
      firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm y)
    let L1 := fun y : PositiveLengths (Fintype.card p.Edge) =>
      secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm y)
    let t0 := fun y => sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
      (L0 y).val (L0 y).property R hR j hj f /
        wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
          (carrierBoundaryLengths (d (selectedRoots p 0)) (L0 y).val)
    let t1 := fun y => sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
      (L1 y).val (L1 y).property S hS k hk q /
        wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
          (carrierBoundaryLengths (d (selectedRoots p 1)) (L1 y).val)
    let weight := fun y => ((∏ e,y.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
      (t0 y * t1 y)
    let μ := positiveLengthMeasure.restrict (physicalBox (Fintype.card p.Edge) L₀)
    Tendsto (fun i =>
      ∫ y : PositiveLengths (Fintype.card p.Edge),
        (∑' t : ExteriorInner (ns i) p,
          printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
            R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y) / (ns i : ℝ)^2 ∂μ)
      atTop (𝓝 (∫ y, weight y * criticalModel P G T U h d y.val ∂μ)) := by
  intro T U L0 L1 t0 t1 weight μ
  let K := fun i (y : PositiveLengths (Fintype.card p.Edge)) =>
    (∑' t : ExteriorInner (ns i) p,
      printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y) / (ns i : ℝ)^2
  let Kinf := fun y : PositiveLengths (Fintype.card p.Edge) =>
    weight y * criticalModel P G T U h d y.val
  let box := physicalBox (Fintype.card p.Edge) L₀
  change Tendsto (fun i => ∫ y, K i y ∂μ) atTop (𝓝 (∫ y, Kinf y ∂μ))
  let _ : IsFiniteMeasure μ := by
    have he : MeasurableEmbedding (Subtype.val :
        PositiveLengths (Fintype.card p.Edge) → (Fin (Fintype.card p.Edge) → ℝ)) :=
      MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths _)
    refine ⟨?_⟩
    change (positiveLengthMeasure.restrict box) univ < ⊤
    rw [Measure.restrict_apply_univ, positiveLengthMeasure, he.comap_apply]
    have hs : Subtype.val '' box ⊆ Icc (fun _ : Fin (Fintype.card p.Edge) => (0 : ℝ))
        (fun _ => L₀) := by
      rintro y ⟨a,ha,rfl⟩
      exact ⟨fun i => (a.property i).le,ha⟩
    exact lt_of_le_of_lt (measure_mono hs) isCompact_Icc.measure_lt_top
  have hU : TendstoUniformlyOn K Kinf atTop box := by
    apply (actual_printed_signed_exterior_dense_uniform W0 S0 F hF p hConn h d st0 st1
      gs ns hg hd L₀ hL₀ R S hR hS j k hj hk f q).mono
    intro y hy e
    exact ⟨(y.property e).le,hy e⟩
  have hInt : ∀ᶠ i in atTop, Integrable (K i) μ := by
    filter_upwards [hg.eventually_ge_atTop 3] with i hi
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    have h11 : (gs i,ns i) ≠ (1,1) := by
      intro e
      have := congrArg Prod.fst e
      dsimp only at this
      omega
    have h20 : (gs i,ns i) ≠ (2,0) := by
      intro e
      have := congrArg Prod.fst e
      dsimp only at this
      omega
    exact (((actual_integral_series_eq_nested W0 S0 F hF cutTopology (gs i) (ns i) hs h11 h20
      k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
      R S hR hS j k hj hk f q).1 p).div_const _).restrict
  exact integral_tendsto_on_finite_box positiveLengthMeasure box
    (measurableSet_physicalBox _ _) K Kinf hU hInt

end WP.V5.Stage1.PairKernelFold
