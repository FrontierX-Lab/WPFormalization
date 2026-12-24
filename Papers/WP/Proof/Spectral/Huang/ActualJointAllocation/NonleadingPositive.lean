import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.NonleadingDense
import Papers.WP.Proof.Combinatorics.LeadingLimit.Complete

/-! The original order-g bound for the full nonleading Huang allocation,
uniform over each fixed physical length box at finite positive density. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped BigOperators Classical ENNReal _root_.Topology

namespace WP.V5.AHJointAllocation
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.OrbitalVolume
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.PairHistogram WP.V5.AHJointKernel WP.V5.Stage1.LeadingLimit
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.NonsimpleFunctional WP.V5.Stage1.ParentBudget

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W₀) (M : HuangBorderedModuliFamily.{u,v,w} G)
  (N : NativeBorderedFamilySource Slices M)

private theorem nonleading_profile_positive_bound {k1 k2 : ℕ} (p : SlotPattern (k1 + k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p) + 1) → ℕ)
    (st₀ : Stable (h (selectedRoots p 0)) (d (selectedRoots p 0) + k1))
    (st₁ : Stable (h (selectedRoots p 1)) (d (selectedRoots p 1) + k2))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam))
    (W : ℝ) (hW : 0 ≤ W) :
    let S := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ x : Fin (Fintype.card p.Edge) → ℝ, (∀ e, x e ∈ Icc 0 W) →
        nonleadingKernel (G := G) S U h d x (g := gs i) (n := ns i) /
          cuspVolume G (gs i) (ns i) ≤ C * (gs i : ℝ) := by
  intro S U
  have hTwo : U.card = 2 := Finset.card_pair
    (fun he => (by decide : (0 : Fin 2) ≠ 1) (selectedRoots_injective p he))
  have hCover (e : Fin (Fintype.card p.Edge)) :
      S.edgeVertex (e, 0) ∈ U ∨ S.edgeVertex (e, 1) ∈ U := by
    obtain ⟨b, i, hbi⟩ := independent_two_root_edge_cover p (Equiv.refl _) e
    have hi : selectedRoots p i ∈ U := by fin_cases i <;> simp [U]
    have hSide : S.edgeVertex (e, b) ∈ U := hbi.symm ▸ hi
    fin_cases b
    · exact Or.inl hSide
    · exact Or.inr hSide
  have hRoot (i) (hi : i ∈ U) : Stable (h i) (S.degree i + d i) := by
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa only [S, first_degree, Nat.add_comm] using st₀
    · simpa only [S, second_degree, Nat.add_comm] using st₁
  have hn := cusps_tendsto_of_positive_density gs ns hg lam hlam hd
  obtain ⟨a, b, ha, hb, hCompact⟩ := actual_parent_eventual_compact gs ns hg lam hlam hd
  obtain ⟨c, L, _, hL, hBudget⟩ := compact_parent_density_budget a b ha hb
  obtain ⟨C, K, hC, _, g₀, hBound⟩ := actual_nonleading_kernel_bound P G S hConn U
    (Or.inr hTwo) hCover h d hRoot W hW a b L ha hb hL
  refine ⟨C, hC.le, ?_⟩
  filter_upwards [hg.eventually_ge_atTop (max g₀ (Nat.ceil K + 2)),
    hn.eventually_ge_atTop (max (∑ i ∈ U, d i) (Nat.ceil K + 2)), hCompact] with i hgi hni hSaddle
  have hg₀ := (le_max_left _ _).trans hgi
  have hgLarge := (le_max_right _ _).trans hgi
  have hnLarge := (le_max_right _ _).trans hni
  have hCusps := (le_max_left _ _).trans hni
  have hLarge : K ≤ min (2 * (gs i : ℝ) - 1) ((ns i - 1 : ℕ) : ℝ) := by
    have hCeil := Nat.le_ceil K
    have hgR : (Nat.ceil K : ℝ) + 2 ≤ gs i := by exact_mod_cast hgLarge
    exact le_min (by linarith) (hCeil.trans (by
      exact_mod_cast (show Nat.ceil K ≤ ns i - 1 by omega)))
  have hRatio := (hBudget (gs i) (ns i) (by omega) (by omega) hSaddle).2
  intro x hx
  simpa only [hTwo, Nat.cast_ofNat, show (2 : ℤ) - 1 = 1 by decide, zpow_one] using
    (hBound (gs i) (ns i) hg₀ hCusps hLarge hRatio hSaddle x hx).2

include W₀ Slices N in
/-- The original all-allocation Huang kernel is O(g) on the entire length
box, with both actual native rooted fibre factors. -/
theorem actual_nonleading_orbital_pattern_positive_bound (m : ℕ) {k1 k2 : ℕ}
    (p : SlotPattern (k1 + k2))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0 < lam)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop (𝓝 lam))
    (f q : ℝ → ℝ) (T S B C W : ℝ) (hW : 0 ≤ W)
    (hf : HuangTest f T B) (hq : HuangTest q S C)
    (hfn : ∀ t, 0 ≤ f t) (hqn : ∀ t, 0 ≤ q t) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in atTop, ∀ x ∈ physicalBox (Fintype.card p.Edge) W,
      ENNReal.ofReal ((cuspVolume G (gs i) (ns i))⁻¹) *
        (∑'a : (Fin (Fintype.card (Vertex p) + 1) → ℕ) ×
            (Fin (ns i) → Fin (Fintype.card (Vertex p) + 1)),
          nonleadingAdmissibleOrbitalKernel M (gs i) m p a (Equiv.refl _) x f q T S) ≤
      ENNReal.ofReal (K * (gs i : ℝ)) := by
  let I := (Fin 2 → Fin (m+3)) × (Fin 2 → Fin (m+3))
  let S2 := twoRootSkeleton p (Equiv.refl _)
  let U : Finset _ := {selectedRoots p 0,selectedRoots p 1}
  let h (t : I) (v : Fin (Fintype.card (Vertex p)+1)) :=
    if v = selectedRoots p 0 then (t.1 0).val else (t.1 1).val
  let d (t : I) (v : Fin (Fintype.card (Vertex p)+1)) :=
    if v = selectedRoots p 0 then (t.2 0).val else (t.2 1).val
  let Good (t : I) : Prop :=
    Stable (h t (selectedRoots p 0)) (d t (selectedRoots p 0)+k1) ∧
    Stable (h t (selectedRoots p 1)) (d t (selectedRoots p 1)+k2) ∧
    2*h t (selectedRoots p 0)+d t (selectedRoots p 0)+k1 ≤ m+2 ∧
    2*h t (selectedRoots p 1)+d t (selectedRoots p 1)+k2 ≤ m+2
  let L0 (x : PositiveLengths (Fintype.card p.Edge)) :=
    firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
  let L1 (x : PositiveLengths (Fintype.card p.Edge)) :=
    secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
  let D (i : ℕ) := (cuspVolume G (gs i) (ns i))⁻¹
  let K (t : I) (i : ℕ) (x : PositiveLengths (Fintype.card p.Edge)) :=
    nonleadingKernel (G := G) S2 U (h t) (d t) x.val (g := gs i) (n := ns i)
  let V0 (t : I) (ht : Good t) (x : PositiveLengths (Fintype.card p.Edge)) :=
    huangCarrierFibre G M (h t (selectedRoots p 0)) (d t (selectedRoots p 0)) k1 ht.1
      (L0 x).val f T
  let V1 (t : I) (ht : Good t) (x : PositiveLengths (Fintype.card p.Edge)) :=
    huangCarrierFibre G M (h t (selectedRoots p 1)) (d t (selectedRoots p 1)) k2 ht.2.1
      (L1 x).val q S
  by_cases hp : S2.Connected
  · have hk := connected_root_degrees_pos p hp
    obtain ⟨K0,hK0,hSource⟩ := Classical.intrinsic_fibre_source W₀ Slices M N
    have hEach (t : I) : ∃ Cₜ : ℝ, 0 ≤ Cₜ ∧
        ∀ᶠ i in atTop, ∀ x ∈ physicalBox (Fintype.card p.Edge) W,
          ENNReal.ofReal (D i) *
            (if ht : Good t then (ENNReal.ofReal (V0 t ht x) * ENNReal.ofReal (V1 t ht x)) *
              ENNReal.ofReal (K t i x) else 0) ≤ ENNReal.ofReal (Cₜ * (gs i : ℝ)) := by
      by_cases ht : Good t
      · let A₀ := K0 * (carrierComplexity (h t (selectedRoots p 0))
          (d t (selectedRoots p 0)) k1 : ℝ) * (1 + T) * Real.exp T * B
        let A₁ := K0 * (carrierComplexity (h t (selectedRoots p 1))
          (d t (selectedRoots p 1)) k2 : ℝ) * (1 + S) * Real.exp S * C
        have hA₀ : 0 ≤ A₀ := by unfold A₀; have := hf.1; have := hf.2.1; positivity
        have hA₁ : 0 ≤ A₁ := by unfold A₁; have := hq.1; have := hq.2.1; positivity
        have hb₀ (x : PositiveLengths (Fintype.card p.Edge)) : V0 t ht x ≤ A₀ :=
          (le_abs_self _).trans
            (((hSource _ _ k1 ht.1 hk.1 f T B hf).2 (L0 x).val (L0 x).property).2.1)
        have hb₁ (x : PositiveLengths (Fintype.card p.Edge)) : V1 t ht x ≤ A₁ :=
          (le_abs_self _).trans
            (((hSource _ _ k2 ht.2.1 hk.2 q S C hq).2 (L1 x).val (L1 x).property).2.1)
        obtain ⟨C₀, hC₀, hProfile⟩ := nonleading_profile_positive_bound (G := G)
          p hp (h t) (d t) ht.1 ht.2.1 gs ns hg lam hlam hd W hW
        refine ⟨A₀ * A₁ * C₀, by positivity, ?_⟩
        filter_upwards [hProfile] with i hi
        intro x hx
        have hBound : D i * K t i x ≤ C₀ * (gs i : ℝ) := by
          simpa only [D, K, S2, U, div_eq_mul_inv, mul_comm] using
            hi x.val (fun e => ⟨(x.property e).le, hx e⟩)
        have hD : 0 ≤ D i := inv_nonneg.mpr ENNReal.toReal_nonneg
        rw [dite_eq_left ht]
        calc
          _ = (ENNReal.ofReal (V0 t ht x) * ENNReal.ofReal (V1 t ht x)) *
              ENNReal.ofReal (D i * K t i x) := by rw [ENNReal.ofReal_mul hD]; ac_rfl
          _ ≤ (ENNReal.ofReal A₀ * ENNReal.ofReal A₁) * ENNReal.ofReal (C₀ * (gs i : ℝ)) :=
            mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hb₀ x))
              (ENNReal.ofReal_le_ofReal (hb₁ x))) (ENNReal.ofReal_le_ofReal hBound)
          _ = _ := by
            rw [← ENNReal.ofReal_mul hA₀, ← ENNReal.ofReal_mul (mul_nonneg hA₀ hA₁)]
            congr 1
            ring
      · exact ⟨0, le_rfl, Eventually.of_forall (fun _ x _ => by
          simp only [dite_eq_right ht, mul_zero, zero_le])⟩
    choose U hU hEventually using hEach
    have hAll := (eventually_all_finite (I := (univ : Set I)) Set.finite_univ).mpr
      (fun t _ => hEventually t)
    refine ⟨∑ t : I, U t, Finset.sum_nonneg (fun t _ => hU t), ?_⟩
    filter_upwards [hAll] with i hi
    intro x hx
    rw [all_actual_nonleading_orbital_allocations_finite_joint_kernels W₀ Slices M N (gs i) m p hp
      x T S B C f q hf hq hfn hqn, Finset.mul_sum]
    apply (Finset.sum_le_sum (fun t _ => hi t (mem_univ _) x hx)).trans_eq
    rw [← ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (hU t) (Nat.cast_nonneg _)),
      Finset.sum_mul]
  · refine ⟨0, le_rfl, Eventually.of_forall (fun i x _ => ?_)⟩
    have hz (a : (Fin (Fintype.card (Vertex p)+1) → ℕ) × (Fin (ns i) → Fin (Fintype.card (Vertex p)+1))) :
        nonleadingAdmissibleOrbitalKernel M (gs i) m p a (Equiv.refl _) x f q T S = 0 := by
      unfold nonleadingAdmissibleOrbitalKernel admissibleOrbitalKernel
      dsimp only [S2] at hp
      simp only [hp,and_false,ite_false,ite_self]
    simp only [hz, tsum_zero, mul_zero, zero_le]

end WP.V5.AHJointAllocation
