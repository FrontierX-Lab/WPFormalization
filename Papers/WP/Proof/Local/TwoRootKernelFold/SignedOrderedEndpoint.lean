import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedKernel
import Papers.WP.Proof.Local.TwoRootKernelFold.OrderedEndpointLimit
import Papers.WP.Proof.Local.TwoRootKernelLimit.Ratios

/-! The original signed ordered-pair density at the dense cusp endpoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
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
open WP.V5.Local.SphereFamily WP.V5.Stage1.PairKernelLimit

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
/-- Bounded signed tests give one bound before every actual common
physical edge array in the box. Both separate slot factors are kept. -/
theorem original_signed_ordered_weight_box_bound {k1 k2 : ℕ}
    (p : SlotPattern (k1+k2))
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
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
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : PositiveLengths (Fintype.card p.Edge),
      (∀ e, y.val e ∈ Icc (0 : ℝ) L₀) → |weight y| ≤ M := by
  dsimp only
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
  let jac := fun y : PositiveLengths (Fintype.card p.Edge) =>
    (∏ e,y.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))
  let weight := fun y => jac y * (t0 y * t1 y)
  let B := max (2*h (selectedRoots p 0)+d (selectedRoots p 0)+k1)
    (2*h (selectedRoots p 1)+d (selectedRoots p 1)+k2)
  obtain ⟨K0,hK0,hf⟩ := f.property.2
  obtain ⟨K1,hK1,hq⟩ := q.property.2
  obtain ⟨C0,hC0,hB0⟩ := uniform_actual_source_ratio_bound W0 S0 F hF R hR j hj B L₀ hL₀
  obtain ⟨C1,hC1,hB1⟩ := uniform_actual_source_ratio_bound W0 S0 F hF S hS k hk B L₀ hL₀
  let M := L₀^(Fintype.card p.Edge) / ((k1.factorial : ℝ)*(k2.factorial : ℝ)) *
    ((C0*K0)*(C1*K1))
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hWeight (y : PositiveLengths (Fintype.card p.Edge))
      (hy : ∀ e, y.val e ∈ Icc (0 : ℝ) L₀) : |weight y| ≤ M := by
    have hL0 (i) : (L0 y).val i ≤ L₀ := by
      change p.slotLengths (fun e => y.val (edgeLab p e)) (Fin.castAdd k2 i) ≤ L₀
      rw [source_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i)]
      exact (hy _).2
    have hL1 (i) : (L1 y).val i ≤ L₀ := by
      change p.slotLengths (fun e => y.val (edgeLab p e)) (Fin.natAdd k1 i) ≤ L₀
      rw [source_slot_length p (fun _=>0) (fun i : Fin 0=>Fin.elim0 i)]
      exact (hy _).2
    have hb0 : |t0 y| ≤ C0*K0 := hB0 _ _ _ st0 (le_max_left _ _) _
      (L0 y).property hL0 f K0 hK0 hf
    have hb1 : |t1 y| ≤ C1*K1 := hB1 _ _ _ st1 (le_max_right _ _) _
      (L1 y).property hL1 q K1 hK1 hq
    have hjac : 0 ≤ jac y := by
      unfold jac
      exact div_nonneg (Finset.prod_nonneg (fun e _ => (y.property e).le)) (by positivity)
    have hjacM : jac y ≤ L₀^(Fintype.card p.Edge) / ((k1.factorial : ℝ)*(k2.factorial : ℝ)) := by
      unfold jac
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc
        _ ≤ ∏ _e : Fin (Fintype.card p.Edge), L₀ :=
          Finset.prod_le_prod₀ (fun e _ => (y.property e).le) (fun e _ => (hy e).2)
        _ = _ := by simp
    simp only [weight, abs_mul, abs_of_nonneg hjac]
    exact mul_le_mul hjacM (mul_le_mul hb0 hb1 (abs_nonneg _) (by positivity))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  exact ⟨M,hM,hWeight⟩

include hF in
/-- The original signed ordered-carrier integrand divided by the square of
the cusp count converges uniformly on the common physical length box.
The limiting Jacobian, the two ordered factorials and both same-measure
bordered root factors are retained. -/
theorem actual_printed_signed_exterior_dense_uniform {k1 k2 : ℕ}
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
    TendstoUniformlyOn (fun i (y : PositiveLengths (Fintype.card p.Edge)) =>
      (∑' t : ExteriorInner (ns i) p,
        printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
          R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y) / (ns i : ℝ)^2)
      (fun y => weight y * criticalModel P G T U h d y.val) atTop
        {y | ∀ e, y.val e ∈ Icc (0 : ℝ) L₀} := by
  dsimp only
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
  let jac := fun y : PositiveLengths (Fintype.card p.Edge) =>
    (∏ e,y.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))
  let weight := fun y => jac y * (t0 y * t1 y)
  change TendstoUniformlyOn _ (fun y => weight y * criticalModel P G T U h d y.val) _ _
  obtain ⟨M,hM,hWeight⟩ := original_signed_ordered_weight_box_bound W0 S0 F hF p h d
    st0 st1 L₀ hL₀ R S hR hS j k hj hk f q
  let K := fun i (y : PositiveLengths (Fintype.card p.Edge)) =>
    (jointKernel P G T U h d (gs i) (ns i) y.val / cuspVolume G (gs i) (ns i)) / (ns i : ℝ)^2
  have hKernel : TendstoUniformlyOn K (fun y => criticalModel P G T U h d y.val)
      atTop {y | ∀ e, y.val e ∈ Icc (0 : ℝ) L₀} := by
    exact (original_ordered_parent_coefficient_dense_uniform P G p hConn h d st0 st1
      gs ns hg hd L₀ hL₀).1
  have hWeighted : TendstoUniformlyOn (fun i y => weight y * K i y)
      (fun y => weight y * criticalModel P G T U h d y.val)
      atTop {y | ∀ e, y.val e ∈ Icc (0 : ℝ) L₀} := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    have hM1 : 0 < M+1 := by linarith
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hKernel (ε/(M+1))
      (div_pos hε hM1)] with i hi
    intro y hy
    have hh := hi y hy
    rw [Real.dist_eq] at hh ⊢
    rw [← mul_sub, abs_mul]
    calc
      _ ≤ (M+1)*|criticalModel P G T U h d y.val-K i y| :=
        mul_le_mul_of_nonneg_right ((hWeight y hy).trans (by linarith)) (abs_nonneg _)
      _ < (M+1)*(ε/(M+1)) := mul_lt_mul_of_pos_left hh hM1
      _ = ε := by field_simp
  apply hWeighted.congr
  filter_upwards [hg.eventually_ge_atTop 2,hd.eventually_ge_atTop (1 : ℝ)]
    with i hgi hdi
  have hgr : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i by omega)
  have hnG : gs i ≤ ns i := by
    have hr := (le_div_iff₀ hgr).mp hdi
    rw [one_mul] at hr
    exact_mod_cast hr
  have hn : 1 ≤ ns i := by omega
  have hPar : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
  intro y _
  have hPoint := printed_signed_exterior_density W0 S0 F hF p hConn h d (gs i)
    hn hPar st0 st1 y R S hR hS j k hj hk f q
  dsimp only at hPoint
  dsimp only
  rw [hPoint]
  dsimp only [K, weight, jac, t0, t1, L0, L1, T, U]
  ring

end WP.V5.Stage1.PairKernelFold
