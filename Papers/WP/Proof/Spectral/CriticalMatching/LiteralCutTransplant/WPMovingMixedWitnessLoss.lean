import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingMixedTupleDiscard
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeWitnessGrowingBox

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.External WP.V5.Critical.DisjointPants
open scoped ENNReal BigOperators _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} {H : HyperbolicCurveGeometry.{u,v,w} G}
  (T : MulticurveTopology.{u,v,w,uT} G H)

/-- In (K.12), the discarded mixed factorial mass is controlled by the
actual marked-cut integral whenever each rejected original ordered tuple
has a permitted marked witness. The original tuple is read in the same order. -/
theorem moving_edge_mixed_loss_le_marked_witness
    {g n d : ℕ} (α : Fin d → ℕ)
    (L B : ℝ) (I : Fin d → Set ℝ) (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (C : (X : G.Moduli g n (fun _ => 0)) → Fin d → Finset (H.Primitive g n X))
    (hC : ∀ X i, ∀ γ ∈ C X i, γ ∈ H.shortPlanar X 2 L ∧ H.length γ ∈ I i)
    (hDis : ∀ X i j, ∀ γ ∈ C X i, ∀ κ ∈ C X j, γ ≠ κ → T.disjoint γ κ)
    (W : ∀ ν : Fin 3, (Fin (Fintype.card (Σ i : Fin d, Fin (α i))) ↪
      Fin (Fintype.card (Σ i : Fin d, Fin (α i)) + ν.val)) →
      T.Orbit g n (Fintype.card (Σ i : Fin d, Fin (α i)) + ν.val) → Prop)
    (hWitness :
      let e := movingBinSlot α
      ∀ (X : G.Moduli g n (fun _ => 0))
        (p : {p : OrderedTuple T X L // ∀ j, H.length (p.val.val j) ∈ I (e j).1}),
        (¬ ∀ j, p.val.val.val j ∈ C X (e j).1) →
        ∃ m : MovingWitnessMark T g n (Fintype.card (Σ i : Fin d, Fin (α i))) W,
        ∃ τ : Fin (Fintype.card (Σ i : Fin d, Fin (α i)) + m.1.val) → H.Primitive g n X,
          T.orbitMem m.2.2.val X τ ∧ (∀ j, τ (m.2.1 j) = p.val.val.val j) ∧
          (∑ j ∈ Finset.univ.filter (· ∉ range m.2.1), H.length (τ j)) ≤ B) :
    let e := movingBinSlot α
    (∫⁻ X : G.Moduli g n (fun _ => 0),
      ((windowCount T X L (fun j => I (e j).1) - ∏ i, (C X i).card.descFactorial (α i) : ℕ) : ℝ≥0∞)
      ∂wpProbability G g n) ≤
      ∫⁻ X, movingMarkedWitnessCount T W (fun j => I (e j).1) B X ∂wpProbability G g n := by
  let e := movingBinSlot α
  let J := fun j => I (e j).1
  let bad (X : G.Moduli g n (fun _ => 0))
      (p : {p : OrderedTuple T X L // ∀ j, H.length (p.val.val j) ∈ J j}) :=
    ¬ ∀ j, p.val.val.val j ∈ C X (e j).1
  have hcount (X : G.Moduli g n (fun _ => 0)) :
      windowCount T X L J - ∏ i, (C X i).card.descFactorial (α i) = Nat.card {p // bad X p} :=
    moving_edge_mixed_loss_eq_rejected_tuple_card T X L I hI (C X) (hC X) (hDis X) α
  change (∫⁻ X, ((windowCount T X L J - ∏ i, (C X i).card.descFactorial (α i) : ℕ) : ℝ≥0∞)
    ∂wpProbability G g n) ≤ ∫⁻ X, movingMarkedWitnessCount T W J B X ∂wpProbability G g n
  simp only [hcount]
  exact rejected_disjoint_tuples_expected_le_moving_marked_witness T W J B L bad hWitness

/-- The fixed-order loss implication needed by (K.12), directly on
the actual normalized WP laws. A vanishing bound on permitted marked
witnesses supplies the mixed deficit limit rather than a separate
assumption on retained factorial moments. -/
theorem moving_edge_mixed_loss_tendsto_zero_of_marked_witness
    (n : ℕ → ℕ) {d : ℕ} (α : Fin d → ℕ)
    (L B : ℕ → ℝ) (I : ℕ → Fin d → Set ℝ)
    (C : (g : ℕ) → (X : G.Moduli g (n g) (fun _ => 0)) → Fin d → Finset (H.Primitive g (n g) X))
    (W : (g : ℕ) → ∀ ν : Fin 3, (Fin (Fintype.card (Σ i : Fin d, Fin (α i))) ↪
      Fin (Fintype.card (Σ i : Fin d, Fin (α i)) + ν.val)) →
      T.Orbit g (n g) (Fintype.card (Σ i : Fin d, Fin (α i)) + ν.val) → Prop)
    (hI : ∀ᶠ g in atTop, Pairwise fun i j => Disjoint (I g i) (I g j))
    (hC : ∀ᶠ g in atTop, ∀ X i, ∀ γ ∈ C g X i, γ ∈ H.shortPlanar X 2 (L g) ∧ H.length γ ∈ I g i)
    (hDis : ∀ᶠ g in atTop, ∀ X i j, ∀ γ ∈ C g X i, ∀ κ ∈ C g X j, γ ≠ κ → T.disjoint γ κ)
    (hWitness :
      let e := movingBinSlot α
      ∀ᶠ g in atTop, ∀ (X : G.Moduli g (n g) (fun _ => 0))
        (p : {p : OrderedTuple T X (L g) // ∀ j, H.length (p.val.val j) ∈ I g (e j).1}),
        (¬ ∀ j, p.val.val.val j ∈ C g X (e j).1) →
        ∃ m : MovingWitnessMark T g (n g) (Fintype.card (Σ i : Fin d, Fin (α i))) (W g),
        ∃ τ : Fin (Fintype.card (Σ i : Fin d, Fin (α i)) + m.1.val) → H.Primitive g (n g) X,
          T.orbitMem m.2.2.val X τ ∧ (∀ j, τ (m.2.1 j) = p.val.val.val j) ∧
          (∑ j ∈ Finset.univ.filter (· ∉ range m.2.1), H.length (τ j)) ≤ B g)
    (hRate : Tendsto (fun g => ∫⁻ X,
      movingMarkedWitnessCount T (W g) (fun j => I g (movingBinSlot α j).1) (B g) X
        ∂wpProbability G g (n g)) atTop (𝓝 0)) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      ((windowCount T X (L g) (fun j => I g (movingBinSlot α j).1) -
        ∏ i, (C g X i).card.descFactorial (α i) : ℕ) : ℝ≥0∞)
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRate
    (Eventually.of_forall (fun _ => bot_le))
  filter_upwards [hI,hC,hDis,hWitness] with g hi hc hd hw
  exact moving_edge_mixed_loss_le_marked_witness T α (L g) (B g) (I g) hi (C g) hc hd (W g) hw


/-- The genuine (K.12) mixed loss in the moving cusp regime, with the
statistical rate derived from the original cut-integral estimate.
The geometric input is the actual bounded non-pants component. -/
theorem moving_edge_mixed_loss_tendsto_zero_of_complex_witness
    (MI : MirzakhaniIntegration G H T)
    (n : ℕ → ℕ) {d : ℕ} (α : Fin d → ℕ)
    (hc : Tendsto (fun g => WP.V5.Task2.CriticalMoving.cuspScale g (n g)) atTop (𝓝 0))
    (hclog : Tendsto (fun g => WP.V5.Task2.CriticalMoving.cuspScale g (n g) * Real.log g) atTop atTop)
    (L B U : ℕ → ℝ) (I : ℕ → Fin d → Set ℝ)
    (C : (g : ℕ) → (X : G.Moduli g (n g) (fun _ => 0)) → Fin d → Finset (H.Primitive g (n g) X))
    (hU : ∀ᶠ g in atTop, 0 ≤ U g)
    (hlog : Tendsto (fun g => U g / Real.log (g:ℝ)) atTop (𝓝 0))
    (hIU : ∀ᶠ g in atTop, ∀ i, I g i ⊆ Set.Icc 0 (U g))
    (hBU : ∀ᶠ g in atTop, B g ≤ U g)
    (hI : ∀ᶠ g in atTop, Pairwise fun i j => Disjoint (I g i) (I g j))
    (hC : ∀ᶠ g in atTop, ∀ X i, ∀ γ ∈ C g X i, γ ∈ H.shortPlanar X 2 (L g) ∧ H.length γ ∈ I g i)
    (hDis : ∀ᶠ g in atTop, ∀ X i j, ∀ γ ∈ C g X i, ∀ κ ∈ C g X j, γ ≠ κ → T.disjoint γ κ)
    (K : ℝ)
    (hWitness :
      let e := movingBinSlot α
      let r := Fintype.card (Σ i : Fin d, Fin (α i))
      ∀ᶠ g in atTop, ∀ (X : G.Moduli g (n g) (fun _ => 0))
        (p : {p : OrderedTuple T X (L g) // ∀ j, H.length (p.val.val j) ∈ I g (e j).1}),
        (¬ ∀ j, p.val.val.val j ∈ C g X (e j).1) →
        ∃ (ν : Fin 3) (ι : Fin r ↪ Fin (r+ν.val)) (o : T.Orbit g (n g) (r+ν.val)),
          Nonempty (WP.V5.Stage1.TrueCutExpectation.NumericBadRoot (T.cut o) K) ∧
          ∃ τ : Fin (r+ν.val) → H.Primitive g (n g) X,
            T.orbitMem o X τ ∧ (∀ j, τ (ι j) = p.val.val.val j) ∧
            (∑ j ∈ Finset.univ.filter (· ∉ range ι), H.length (τ j)) ≤ B g) :
    Tendsto (fun g => ∫⁻ X : G.Moduli g (n g) (fun _ => 0),
      ((windowCount T X (L g) (fun j => I g (movingBinSlot α j).1) -
        ∏ i, (C g X i).card.descFactorial (α i) : ℕ) : ℝ≥0∞)
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let r := Fintype.card (Σ i : Fin d, Fin (α i))
  by_cases hr : 1 ≤ r
  · let W (g : ℕ) (ν : Fin 3) (_ : Fin r ↪ Fin (r+ν.val)) (o : T.Orbit g (n g) (r+ν.val)) :=
      Nonempty (WP.V5.Stage1.TrueCutExpectation.NumericBadRoot (T.cut o) K)
    have hn : ∀ᶠ g in atTop, 1 ≤ n g ∧ (n g : ℝ) ≤ 1 * Real.sqrt g := by
      filter_upwards [hc.eventually (Iio_mem_nhds zero_lt_one),
        hclog.eventually (eventually_ge_atTop (1:ℝ)),eventually_ge_atTop (1:ℕ)]
        with g hn hgrowth hg
      change WP.V5.Task2.CriticalMoving.cuspScale g (n g) < 1 at hn
      have hg₀ : (0:ℝ) < g := by exact_mod_cast (show 0<g by omega)
      refine ⟨?_,((div_lt_iff₀ (Real.sqrt_pos.mpr hg₀)).mp hn).le⟩
      by_contra! hzero
      have he : n g = 0 := by omega
      change 1 ≤ WP.V5.Task2.CriticalMoving.cuspScale g (n g) * Real.log g at hgrowth
      rw [he] at hgrowth
      norm_num [WP.V5.Task2.CriticalMoving.cuspScale] at hgrowth
    have hRate := moving_marked_witness_tendsto_zero_of_complex_component T MI r hr
      n 1 one_pos hn (fun g j => I g (movingBinSlot α j).1) B U hU hlog
      (hIU.mono (fun _ h j => h (movingBinSlot α j).1)) hBU W K
      (Eventually.of_forall (fun _ _ _ _ h => h))
    apply moving_edge_mixed_loss_tendsto_zero_of_marked_witness T n α L B I C W hI hC hDis _ hRate
    filter_upwards [hWitness] with g hg
    intro X p hp
    obtain ⟨ν,ι,o,ho,τ,hτ,hOld,hNew⟩ := hg X p hp
    exact ⟨⟨ν,ι,⟨o,ho⟩⟩,τ,hτ,hOld,hNew⟩
  · have hEmpty : r = 0 := by omega
    apply Tendsto.congr' ?_ (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ≥0∞)) atTop (𝓝 0))
    filter_upwards [hI,hC,hDis] with g hi hC_g hD_g
    have hPoint (X : G.Moduli g (n g) (fun _ => 0)) :
        windowCount T X (L g) (fun j => I g (movingBinSlot α j).1) -
          ∏ i, (C g X i).card.descFactorial (α i) = 0 := by
      rw [moving_edge_mixed_loss_eq_rejected_tuple_card T X (L g) (I g) hi (C g X) (hC_g X) (hD_g X) α]
      exact Nat.card_eq_zero.mpr (Or.inl ⟨fun p =>
        p.property (fun j => Fin.elim0 (Fin.cast hEmpty j))⟩)
    simp only [hPoint,Nat.cast_zero,lintegral_zero]

end WP.V5.Stage1.LiteralCutTransplant
