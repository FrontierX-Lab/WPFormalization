import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedExteriorSupport
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedExteriorIntegrability
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedEndpoint
import Papers.WP.Proof.Local.TwoRootKernelFold.OriginalNonleadingGenus
import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Source

/-! The complete signed nonleading contribution on the original full length measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators _root_.Topology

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
open WP.V5.Stage1.RootedProfile WP.V5.Stage1.RootedNonleading WP.V5.DenseTwoCarrier
open WP.V5.Stage1.PairHistogram WP.V5.Stage1.JointPositiveKernel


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
/-- All original nonleading signed allocations at fixed ordered carrier types
have a jointly integrable density and an $o(n^2)$ expectation on the
original full physical length measure. -/
theorem actual_printed_signed_nonleading_exterior_dense_integral
    (cutTopology : MulticurveTopology.{u,v,w,z} G H) {k1 k2 : ℕ}
    (p : SlotPattern (k1+k2)) (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let keep (i : ℕ) (a : Fin (Fintype.card (Vertex p)+1) → ℕ) :=
      outsideGenus U a ∈ nonleadingExteriorGenus T U h (gs i)
    let K := fun i (x : PositiveLengths (Fintype.card p.Edge)) =>
      (∑' t : ExteriorInner (ns i) p,
        @ite ℝ (keep i t.1) (Classical.propDecidable _)
          (printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
            R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x) 0) / (ns i : ℝ)^2
    (∀ᶠ i in atTop, Integrable (K i) positiveLengthMeasure) ∧
    Tendsto (fun i => ∫ x, K i x ∂positiveLengthMeasure) atTop (𝓝 0) := by
  intro T U keep K
  let V := DisjointSourceWindow.pairCurveWindow R S j k
  have hV : 0 ≤ V := pair_curve_window_nonneg R S j k hR
  let box := physicalBox (Fintype.card p.Edge) V
  let μ := positiveLengthMeasure.restrict box
  have hbox : MeasurableSet box := measurableSet_physicalBox _ V
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict_physicalBox _ V
  have hCard : U.card = 2 := Finset.card_pair
    (fun e => (by decide : (0 : Fin 2) ≠ 1) ((selectedRoots_injective p) e))
  have hRoot (i) (hi : i ∈ U) : WP.Stable (h i) (T.degree i + d i) := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa only [T, first_degree, Nat.add_comm] using st0
    · simpa only [T, second_degree, Nat.add_comm] using st1
  have hCover (f) : T.edgeVertex (f,0) ∈ U ∨ T.edgeVertex (f,1) ∈ U := by
    obtain ⟨e,i,hi⟩ := independent_two_root_edge_cover p (Equiv.refl _) f
    have hm : selectedRoots p i ∈ U := by
      fin_cases i <;> simp [U]
    have he : T.edgeVertex (f,e) ∈ U := hi.symm ▸ hm
    fin_cases e
    · exact Or.inl he
    · exact Or.inr he
  let H := fun i (x : Fin (Fintype.card p.Edge) → ℝ) =>
    (nonleadingKernel (G := G) T U h d x (g := gs i) (n := ns i) /
      cuspVolume G (gs i) (ns i)) / (ns i : ℝ)^2
  let W : Set (Fin (Fintype.card p.Edge) → ℝ) :=
    {x | ∀ e, x e ∈ Icc (0:ℝ) V}
  have hUniform : TendstoUniformlyOn H (fun _ => 0) atTop W := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    by_contra hLate
    have hBad : ∃ᶠ i in atTop, ∃ x ∈ W, ε ≤ |H i x| := by
      simpa only [not_forall, not_imp, not_lt, exists_prop, Real.dist_eq, zero_sub, abs_neg]
        using not_eventually.mp hLate
    have hChoose : ∀ i, ∃ x ∈ W, ((∃ y ∈ W, ε ≤ |H i y|) → ε ≤ |H i x|) := by
      intro i
      by_cases h : ∃ y ∈ W, ε ≤ |H i y|
      · obtain ⟨y,hy,hεy⟩ := h
        exact ⟨y,hy,fun _ => hεy⟩
      · exact ⟨fun _ => 0,fun _ => ⟨le_rfl,hV⟩,fun h' => (h h').elim⟩
    choose xs hxs hChoice using hChoose
    have hLim : Tendsto (fun i => H i (xs i)) atTop (𝓝 0) :=
      actual_two_carrier_nonleading_dense_sequential P G T hConn U hCard hCover h d hRoot
        gs ns hg hd V hV xs hxs
    obtain ⟨i,hi,hi'⟩ := (hBad.and_eventually (Metric.tendsto_nhds.mp hLim ε hε)).exists
    have hlt : |H i (xs i)| < ε := by simpa only [Real.dist_eq,sub_zero] using hi'
    exact (not_lt_of_ge (hChoice i hi)) hlt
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
  obtain ⟨M,hM,hWeight⟩ := original_signed_ordered_weight_box_bound W0 S0 F hF p h d
    st0 st1 V hV R S hR hS j k hj hk f q
  have hGood : ∀ᶠ i in atTop, 3 ≤ gs i ∧ 1 ≤ ns i := by
    filter_upwards [hg.eventually_ge_atTop 3,hd.eventually_ge_atTop (1:ℝ)] with i hi hd'
    have hp : 0 < (gs i : ℝ) := by exact_mod_cast (show 0 < gs i by omega)
    have hle : gs i ≤ ns i := by
      have hr := (le_div_iff₀ hp).mp hd'
      rw [one_mul] at hr
      exact_mod_cast hr
    exact ⟨hi,by omega⟩
  have hStable (i : ℕ) (hi : 3 ≤ gs i) : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
  have h11 (i : ℕ) (hi : 3 ≤ gs i) : (gs i,ns i) ≠ (1,1) := by
    intro e
    have he := congrArg Prod.fst e
    dsimp only at he
    omega
  have h20 (i : ℕ) (hi : 3 ≤ gs i) : (gs i,ns i) ≠ (2,0) := by
    intro e
    have he := congrArg Prod.fst e
    dsimp only at he
    omega
  constructor
  · filter_upwards [hGood] with i hi
    exact printed_signed_exterior_filtered_integrable W0 S0 F hF cutTopology
      (gs i) (ns i) k1 k2 (hStable i hi.1) (h11 i hi.1) (h20 i hi.1) p
      (h ∘ selectedRoots p) (d ∘ selectedRoots p) R S hR hS j k hj hk f q
      (keep i) ((ns i:ℝ)^2)
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hMass : 0 ≤ μ.real univ := by positivity
    have hM1 : 0 < M+1 := by linarith
    have hμ1 : 0 < μ.real univ+1 := by linarith
    let a := ε/((M+1)*(μ.real univ+1))
    have ha : 0 < a := div_pos hε (mul_pos hM1 hμ1)
    filter_upwards [hGood,Metric.tendstoUniformlyOn_iff.mp hUniform a ha] with i hi hsmall
    have hReduce : (∫ x, K i x ∂positiveLengthMeasure) = ∫ x, K i x ∂μ :=
      printed_signed_exterior_integral_eq_physical_box W0 S0 F hF cutTopology
        (gs i) (ns i) k1 k2 (hStable i hi.1) (h11 i hi.1) (h20 i hi.1) p
        (h ∘ selectedRoots p) (d ∘ selectedRoots p) R S hR hS j k hj hk f q
        (keep i) ((ns i:ℝ)^2)
    have hNorm : ∀ᵐ x ∂μ, ‖K i x‖ ≤ M*a := by
      filter_upwards [ae_restrict_mem (μ := positiveLengthMeasure) hbox] with x hx
      have hX (e) : x.val e ∈ Icc (0:ℝ) V := ⟨(x.property e).le,hx e⟩
      have hPoint := printed_signed_exterior_profile_density W0 S0 F hF p hConn h d
        (gs i) hi.2 (hStable i hi.1) st0 st1 x R S hR hS j k hj hk f q
        (nonleadingExteriorGenus T U h (gs i)) (nonleading_exterior_genus_sum T hConn U h (gs i))
      dsimp only at hPoint
      rw [nonleading_exterior_profile_kernel P G T hConn U h d (gs i) (ns i) x.val] at hPoint
      have hMask :
          (∑' t : ExteriorInner (ns i) p,
            @ite ℝ (keep i t.1) (Classical.propDecidable _)
              (printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p)
                (d ∘ selectedRoots p) R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x) 0) =
          ∑' t : ExteriorInner (ns i) p,
            if outsideGenus U t.1 ∈ nonleadingExteriorGenus T U h (gs i) then
              printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p)
                (d ∘ selectedRoots p) R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
            else 0 := by
        apply tsum_congr
        intro t
        dsimp only [keep]
        by_cases ht : outsideGenus U t.1 ∈ nonleadingExteriorGenus T U h (gs i)
        · simp only [ite_eq_left ht]
        · simp only [ite_eq_right ht]
      have hFac : K i x = weight x * H i x := by
        dsimp only [K]
        rw [hMask,hPoint]
        dsimp only [weight,H,t0,t1,L0,L1,T,U]
        ring
      have hSmall : |H i x.val| ≤ a := by
        have hh := hsmall x.val hX
        rw [Real.dist_eq,zero_sub,abs_neg] at hh
        exact hh.le
      rw [hFac,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hWeight x hX) hSmall (abs_nonneg _) hM
    rw [Real.dist_eq,sub_zero,hReduce,← Real.norm_eq_abs]
    calc
      _ ≤ (M*a)*μ.real univ := norm_integral_le_of_norm_le_const hNorm
      _ ≤ ((M+1)*a)*μ.real univ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ha.le) hMass
      _ < ((M+1)*a)*(μ.real univ+1) :=
        mul_lt_mul_of_pos_left (by linarith) (mul_pos hM1 ha)
      _ = ε := by
        dsimp only [a]
        field_simp

end WP.V5.Stage1.PairKernelFold
