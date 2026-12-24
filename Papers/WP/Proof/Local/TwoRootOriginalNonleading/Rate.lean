import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Types
import Papers.WP.Proof.Local.FiniteDensityLaw.W4Nonleading
import Papers.WP.Proof.Local.TwoRootKernelLimit.Weighted

/-! The original two-root nonleading bound on the same canonical lengths,
uniform in both Borel tests at fixed physical windows. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Topology
namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.External.HyperbolicPacking WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.Local.CutSlot WP.V5.CutSupport WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PositivePairSource WP.V5.Stage1.PairKernelLimit
open WP.V5.Stage1.JointPositiveKernel WP.V5.Stage1.RootedNonleading WP.V5.Stage1.PairPositive
open WP.V5.Stage1.PairSourceWeight WP.V5.Local.FiniteDensityLaw WP.V5.RootRegularity
open WP.V5.OuterAssembly WP.V5.Spectral
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀(g n : ℕ)(st : WP.Stable g n)(L : Fin n → ℝ)(hL : ∀i,0≤L i)
    (R : ℝ)(hR : 0≤R)(j : ℕ)(hj : 0<j)(f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- The actual allocation kernel has the W.4(ii) `O(g)` bound for two
roots after normalization by the cusp volume. Both rooted test bounds
are arbitrary and the constants precede the tests. -/
theorem eventual_nonleading_pair_pattern_bound (M : ℕ) {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (R S W : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun m => (ns m : ℝ) / (gs m : ℝ)) atTop (𝓝 lam)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop,
      ∀ (f : BorelWindowTest R j) (q : BorelWindowTest S k) (K Q : ℝ),
        0 ≤ K → 0 ≤ Q → (∀ t, |f.val t| ≤ K) → (∀ t, |q.val t| ≤ Q) →
        ∀ x ∈ physicalBox (Fintype.card p.Edge) W,
          ENNReal.ofReal ((cuspVolume G (gs m) (ns m))⁻¹) *
            (∑' a : (Fin (Fintype.card (Vertex p)+1) → ℕ) ×
                (Fin (ns m) → Fin (Fintype.card (Vertex p)+1)),
              nonleadingAllocationKernel F (gs m) M p a (Equiv.refl _) x R S hR hS j k hj hk f q) ≤
              ENNReal.ofReal (C * (gs m : ℝ) * K * Q) := by
  let T := twoRootSkeleton p (Equiv.refl (Fin (Fintype.card p.Edge)))
  let U : Finset (Fin (Fintype.card (Vertex p)+1)) := {selectedRoots p 0, selectedRoots p 1}
  by_cases hConn : (twoRootSkeleton p (Equiv.refl _)).Connected
  · have h01 : selectedRoots p 0 ≠ selectedRoots p 1 := by
      intro hh
      exact (by decide : (0 : Fin 2) ≠ 1) ((selectedRoots_injective p) hh)
    have hCard : U.card = 2 := Finset.card_pair h01
    have hdeg0 : T.degree (selectedRoots p 0) = k1 := by
      change Fintype.card (CarrierSide (T.cutData (fun _ => 0) (fun i : Fin 0 => Fin.elim0 i))
        (selectedRoots p 0)) = k1
      simpa only [Fintype.card_fin] using
        (Fintype.card_congr (independentFirstLab p (Equiv.refl _) (fun _ => 0)
          (fun i : Fin 0 => Fin.elim0 i))).symm
    have hdeg1 : T.degree (selectedRoots p 1) = k2 := by
      change Fintype.card (CarrierSide (T.cutData (fun _ => 0) (fun i : Fin 0 => Fin.elim0 i))
        (selectedRoots p 1)) = k2
      simpa only [Fintype.card_fin] using
        (Fintype.card_congr (independentSecondLab p (Equiv.refl _) (fun _ => 0)
          (fun i : Fin 0 => Fin.elim0 i))).symm
    have hCover : ∀ e, T.edgeVertex (e,0) ∈ U ∨ T.edgeVertex (e,1) ∈ U := by
      intro e
      obtain ⟨b,i,hbi⟩ := independent_two_root_edge_cover p (Equiv.refl _) e
      have hi : selectedRoots p i ∈ U := by fin_cases i <;> simp [U]
      fin_cases b
      · exact Or.inl (hbi ▸ hi)
      · exact Or.inr (hbi ▸ hi)
    let Types := (Fin 2 → Fin (M+3)) × (Fin 2 → Fin (M+3))
    let gon (t : Types) (v : Fin (Fintype.card (Vertex p)+1)) :=
      if v = selectedRoots p 0 then (t.1 0).val else (t.1 1).val
    let cus (t : Types) (v : Fin (Fintype.card (Vertex p)+1)) :=
      if v = selectedRoots p 0 then (t.2 0).val else (t.2 1).val
    let Good (t : Types) : Prop :=
      WP.Stable (gon t (selectedRoots p 0)) (cus t (selectedRoots p 0)+k1) ∧
      WP.Stable (gon t (selectedRoots p 1)) (cus t (selectedRoots p 1)+k2) ∧
      2*gon t (selectedRoots p 0)+cus t (selectedRoots p 0)+k1≤M+2 ∧
      2*gon t (selectedRoots p 1)+cus t (selectedRoots p 1)+k2≤M+2
    let Kval (t : Types) (m : ℕ) (x : Fin (Fintype.card p.Edge) → ℝ) :=
      nonleadingKernel (G := G) T U (gon t) (cus t) x (g := gs m) (n := ns m)
    have hEach (t : Types) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m in atTop, Good t →
        ∀ x, (∀ e, x e ∈ Icc 0 W) →
          Kval t m x / cuspVolume G (gs m) (ns m) ≤ C * (gs m : ℝ) := by
      by_cases ht : Good t
      · have hRoot : ∀ i ∈ U, WP.Stable (gon t i) (T.degree i+cus t i) := by
          intro i hi
          change i ∈ ({selectedRoots p 0, selectedRoots p 1} : Finset _) at hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rcases hi with rfl|rfl
          · simpa only [hdeg0, Nat.add_comm] using ht.1
          · simpa only [hdeg1, Nat.add_comm] using ht.2.1
        obtain ⟨C,hC,hAll⟩ := eventual_nonleading_source_bound (G := G) T hConn U (Or.inr hCard)
          hCover (gon t) (cus t) hRoot gs ns hg lam hlam hd W hW
        refine ⟨C,hC.le,?_⟩
        filter_upwards [hAll] with m hm
        intro _ x hx
        simpa [Kval,hCard] using (hm x hx).2
      · exact ⟨0, le_rfl, Filter.Eventually.of_forall (fun _ h => (ht h).elim)⟩
    choose C hC hRates using hEach
    obtain ⟨A0,hA0,hB0⟩ := uniform_actual_source_ratio_bound W0 S0 F hF R hR j hj (M+2) W hW
    obtain ⟨A1,hA1,hB1⟩ := uniform_actual_source_ratio_bound W0 S0 F hF S hS k hk (M+2) W hW
    have hAll := (eventually_all_finite (I := (univ : Set Types)) Set.finite_univ).mpr
      (fun t _ => hRates t)
    refine ⟨∑ t, A0*A1*C t, Finset.sum_nonneg (fun t _ => mul_nonneg (mul_nonneg hA0 hA1) (hC t)), ?_⟩
    filter_upwards [hAll] with m hm
    intro f q K Q hK hQ hf hq x hx
    let L0 := firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
    let L1 := secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
    have hL0 : ∀ i, L0.val i ≤ W := by
      intro i
      change p.slotLengths (fun e => x.val (edgeLab p e)) (Fin.castAdd k2 i) ≤ W
      rw [source_slot_length p (fun _ => 0) (fun i : Fin 0 => Fin.elim0 i)]
      exact hx _
    have hL1 : ∀ i, L1.val i ≤ W := by
      intro i
      change p.slotLengths (fun e => x.val (edgeLab p e)) (Fin.natAdd k1 i) ≤ W
      rw [source_slot_length p (fun _ => 0) (fun i : Fin 0 => Fin.elim0 i)]
      exact hx _
    let sc := (cuspVolume G (gs m) (ns m))⁻¹
    have hsc : 0 ≤ sc := inv_nonneg.mpr ENNReal.toReal_nonneg
    rw [all_nonleading_allocations_finite_joint_kernels F (gs m) M p hConn,
      Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ENNReal.ofReal_sum_of_nonneg (fun t _ => by have hCt := hC t; positivity)]
    apply Finset.sum_le_sum
    intro t _
    let R0 (hs : Good t) := sourceWPIntegral F (gon t (selectedRoots p 0))
      (cus t (selectedRoots p 0)) k1 hs.1 L0.val L0.property R hR j hj (positiveTest f) /
      wpVolume G (gon t (selectedRoots p 0)) (cus t (selectedRoots p 0)+k1)
        (carrierBoundaryLengths (cus t (selectedRoots p 0)) L0.val)
    let R1 (hs : Good t) := sourceWPIntegral F (gon t (selectedRoots p 1))
      (cus t (selectedRoots p 1)) k2 hs.2.1 L1.val L1.property S hS k hk (positiveTest q) /
      wpVolume G (gon t (selectedRoots p 1)) (cus t (selectedRoots p 1)+k2)
        (carrierBoundaryLengths (cus t (selectedRoots p 1)) L1.val)
    change ENNReal.ofReal sc * (if hs : Good t then
      ENNReal.ofReal (R0 hs) * ENNReal.ofReal (R1 hs) * ENNReal.ofReal (Kval t m x.val) else 0)
        ≤ ENNReal.ofReal (A0*A1*C t*(gs m : ℝ)*K*Q)
    by_cases ht : Good t
    · rw [dite_eq_left ht]
      have hr0 : R0 ht ≤ A0*K := (le_abs_self _).trans
        (hB0 _ _ _ ht.1 ht.2.2.1 _ L0.property hL0 _ K hK (positiveTest_bound f K hK hf))
      have hr1 : R1 ht ≤ A1*Q := (le_abs_self _).trans
        (hB1 _ _ _ ht.2.1 ht.2.2.2 _ L1.property hL1 _ Q hQ (positiveTest_bound q Q hQ hq))
      have hc := hm t (Set.mem_univ t) ht x.val (fun e => ⟨(x.property e).le, hx e⟩)
      calc
        _ = (ENNReal.ofReal (R0 ht) * ENNReal.ofReal (R1 ht)) *
            ENNReal.ofReal (Kval t m x.val / cuspVolume G (gs m) (ns m)) := by
          have hMap : ENNReal.ofReal sc * ENNReal.ofReal (Kval t m x.val) =
              ENNReal.ofReal (Kval t m x.val / cuspVolume G (gs m) (ns m)) := by
            rw [← ENNReal.ofReal_mul hsc]
            congr 1
            unfold sc
            ring
          rw [← hMap]
          ac_rfl
        _ ≤ (ENNReal.ofReal (A0*K)*ENNReal.ofReal (A1*Q)) * ENNReal.ofReal (C t * (gs m : ℝ)) :=
          mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal hr0) (ENNReal.ofReal_le_ofReal hr1))
            (ENNReal.ofReal_le_ofReal hc)
        _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hA0 hK), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
    · simp only [dite_eq_right ht, mul_zero, zero_le]
  · refine ⟨0,le_rfl, Filter.Eventually.of_forall (fun m f q K Q _ _ _ _ x _ => ?_)⟩
    have hz (a : (Fin (Fintype.card (Vertex p)+1) → ℕ) ×
        (Fin (ns m) → Fin (Fintype.card (Vertex p)+1))) :
        nonleadingAllocationKernel F (gs m) M p a (Equiv.refl _) x R S hR hS j k hj hk f q = 0 := by
      simp [nonleadingAllocationKernel, admissiblePositiveKernel, hConn]
    simp only [hz, tsum_zero, mul_zero, zero_le]

end WP.V5.Stage1.PairKernelFold
