import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.Prod
import Papers.WP.Proof.Probability.V5DoeblinPathCouplingProposal.EndpointCoupling
import Papers.WP.Proof.Probability.V5DoeblinPathCouplingProposal.MeetingTime
import Papers.WP.Proof.Probability.V5DoeblinPathCouplingProposal.Target
import Papers.WP.Proof.Probability.V5SpineClassical.StationaryTrajectory

/-! A finite-step Doeblin coupling of the original whole-path laws.
The endpoint coupling selects block boundaries. Standard Borel conditional
kernels recover the intermediate states of the actual finite trajectories.
The stitched paths have the original Ionescu–Tulcea marginals. -/

noncomputable section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Finset Preorder Set
open scoped ENNReal

namespace WP.Probability.DoeblinPathCouplingProposal

open SpineClassical SpineClassicalProposal

section BlockBridge

variable {E : Type} [MeasurableSpace E]

/-- A block includes both boundary states and all intermediate states. -/
abbrev Block (E : Type) (m : ℕ) := Finset.Iic m → E

/-- Time zero of a finite block. -/
def blockStart (m : ℕ) (b : Block E m) : E := b ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩

/-- Time `m` of a finite block. -/
def blockEnd (m : ℕ) (b : Block E m) : E := historyEndState m b

theorem measurable_blockStart (m : ℕ) : Measurable (blockStart (E := E) m) :=
  measurable_pi_apply _

theorem measurable_blockEnd (m : ℕ) : Measurable (blockEnd (E := E) m) :=
  measurable_pi_apply _

/-- The first `m + 1` states of the original homogeneous trajectory. -/
def homogeneousBlock (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) : Kernel E (Block E m) :=
  (homogeneousTrajectory K).map (frestrictLe m)

instance (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    IsMarkovKernel (homogeneousBlock K m) :=
  Kernel.IsMarkovKernel.map _ (measurable_frestrictLe m)

theorem homogeneousBlock_map_start (K : Kernel E E) [IsMarkovKernel K]
    (m : ℕ) (x : E) : (homogeneousBlock K m x).map (blockStart m) = Measure.dirac x := by
  rw [homogeneousBlock, Kernel.map_apply _ (measurable_frestrictLe m),
    Measure.map_map (measurable_blockStart m) (measurable_frestrictLe m)]
  change (Kernel.traj (X := fun _ => E) (stationaryHistoryKernel K) 0 (fun _ => x)).map
    (fun w => w 0) = Measure.dirac x
  simpa only [Nat.zero_add, pow_zero, show (1 : Kernel E E) = Kernel.id from rfl,
    Kernel.id_apply] using stationary_history_traj_state K 0 0 (fun _ => x)

theorem homogeneousBlock_map_end (K : Kernel E E) [IsMarkovKernel K]
    (m : ℕ) (x : E) : (homogeneousBlock K m x).map (blockEnd m) = (K ^ m) x := by
  rw [homogeneousBlock, Kernel.map_apply _ (measurable_frestrictLe m),
    Measure.map_map (measurable_blockEnd m) (measurable_frestrictLe m)]
  change (Kernel.traj (X := fun _ => E) (stationaryHistoryKernel K) 0 (fun _ => x)).map
    (fun w => w m) = (K ^ m) x
  simpa only [Nat.zero_add] using stationary_history_traj_state K 0 m (fun _ => x)

theorem homogeneousBlock_ae_start [MeasurableSingletonClass E]
    (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) (x : E) :
    ∀ᵐ b ∂homogeneousBlock K m x, blockStart m b = x := by
  have h : ∀ᵐ y ∂(homogeneousBlock K m x).map (blockStart m), y = x := by
    rw [homogeneousBlock_map_start]
    exact (ae_dirac_iff (a := x) (p := fun y => y = x) (measurableSet_singleton x)).mpr rfl
  exact ae_of_ae_map (measurable_blockStart m).aemeasurable h

private theorem measurable_endpointAndBlockMap (m : ℕ) :
    Measurable (fun b : Block E m => (blockEnd m b, b)) :=
  (measurable_blockEnd m).prodMk measurable_id

/-- The graph of the actual end state under the original block distribution. -/
def endpointAndBlock (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    Kernel E (E × Block E m) :=
  (homogeneousBlock K m).map (fun b => (blockEnd m b, b))

instance (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    IsMarkovKernel (endpointAndBlock K m) :=
  Kernel.IsMarkovKernel.map _ (measurable_endpointAndBlockMap m)

theorem endpointAndBlock_fst (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    (endpointAndBlock K m).fst = K ^ m := by
  apply Kernel.ext
  intro x
  rw [Kernel.fst_apply, endpointAndBlock, Kernel.map_apply _ (measurable_endpointAndBlockMap m),
    Measure.map_map measurable_fst (measurable_endpointAndBlockMap m)]
  exact homogeneousBlock_map_end K m x

theorem endpointAndBlock_snd (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    (endpointAndBlock K m).snd = homogeneousBlock K m := by
  apply Kernel.ext
  intro x
  rw [Kernel.snd_apply, endpointAndBlock, Kernel.map_apply _ (measurable_endpointAndBlockMap m),
    Measure.map_map measurable_snd (measurable_endpointAndBlockMap m)]
  exact Measure.map_id

/-- The power used as an endpoint law is Markov, via its finite trajectory realization. -/
theorem blockEndpoint_isMarkov (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    IsMarkovKernel (K ^ m) := by
  rw [← endpointAndBlock_fst K m]
  infer_instance

section Bridge

variable [StandardBorelSpace E] [Nonempty E]

/-- One jointly measurable Markov bridge kernel parametrized by both boundary states. -/
def conditionalBlock (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    Kernel (E × E) (Block E m) :=
  (endpointAndBlock K m).condKernel

instance (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    IsMarkovKernel (conditionalBlock K m) := by
  unfold conditionalBlock
  infer_instance

theorem conditionalBlock_disintegrate (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    (K ^ m) ⊗ₖ conditionalBlock K m = endpointAndBlock K m := by
  rw [← endpointAndBlock_fst K m]
  unfold conditionalBlock
  exact Kernel.disintegrate (endpointAndBlock K m) (endpointAndBlock K m).condKernel

/-- Averaging the genuine bridge at the actual endpoint law recovers the original block. -/
theorem conditionalBlock_recovers_block (K : Kernel E E) [IsMarkovKernel K]
    (m : ℕ) (x : E) :
    (conditionalBlock K m).sectR x ∘ₘ (K ^ m) x = homogeneousBlock K m x := by
  let _ : IsMarkovKernel (K ^ m) := blockEndpoint_isMarkov K m
  rw [← Measure.snd_compProd, ← Kernel.compProd_apply_eq_compProd_sectR,
    conditionalBlock_disintegrate]
  exact congrArg (fun k : Kernel E (Block E m) => k x) (endpointAndBlock_snd K m)

/-- Every actual starting point has a full-measure set of endpoints whose bridge
starts at that point and ends at the sampled endpoint. -/
theorem conditionalBlock_ae_graph (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) (x : E) :
    ∀ᵐ y ∂(K ^ m) x, ∀ᵐ b ∂conditionalBlock K m (x, y),
      blockStart m b = x ∧ blockEnd m b = y := by
  let _ : IsMarkovKernel (K ^ m) := blockEndpoint_isMarkov K m
  let p := fun w : E × Block E m => blockStart m w.2 = x ∧ blockEnd m w.2 = w.1
  have hp : MeasurableSet {w | p w} :=
    (measurableSet_eq_fun ((measurable_blockStart m).comp measurable_snd) measurable_const).inter
      (measurableSet_eq_fun ((measurable_blockEnd m).comp measurable_snd) measurable_fst)
  have h : ∀ᵐ w ∂((K ^ m) ⊗ₖ conditionalBlock K m) x, p w := by
    rw [conditionalBlock_disintegrate, endpointAndBlock,
      Kernel.map_apply _ (measurable_endpointAndBlockMap m)]
    apply (ae_map_iff (measurable_endpointAndBlockMap m).aemeasurable hp).mpr
    filter_upwards [homogeneousBlock_ae_start K m x] with b hb
    exact ⟨hb, rfl⟩
  exact Kernel.ae_ae_of_ae_compProd h

/-- Both bridge graphs hold along an arbitrary coupling of the original endpoint rows. -/
theorem conditionalBlock_ae_paired_graph (K : Kernel E E) [IsMarkovKernel K]
    (m : ℕ) (z : E × E) (ρ : Measure (E × E))
    (h₁ : ρ.map Prod.fst = (K ^ m) z.1) (h₂ : ρ.map Prod.snd = (K ^ m) z.2) :
    ∀ᵐ w ∂ρ,
      (∀ᵐ b ∂conditionalBlock K m (z.1, w.1), blockStart m b = z.1 ∧ blockEnd m b = w.1) ∧
      (∀ᵐ b ∂conditionalBlock K m (z.2, w.2), blockStart m b = z.2 ∧ blockEnd m b = w.2) := by
  have hFirst := conditionalBlock_ae_graph K m z.1
  have hSecond := conditionalBlock_ae_graph K m z.2
  rw [← h₁] at hFirst
  rw [← h₂] at hSecond
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hFirst,
    ae_of_ae_map measurable_snd.aemeasurable hSecond] with w hw₁ hw₂
  exact ⟨hw₁, hw₂⟩

end Bridge

end BlockBridge

section PairedBlock

variable {E : Type} [MeasurableSpace E]

abbrev BlockPair (E : Type) (m : ℕ) := Block E m × Block E m

/-- Both initial states of a sampled block pair. -/
def blockPairStart (m : ℕ) (b : BlockPair E m) : E × E :=
  (blockStart m b.1, blockStart m b.2)

/-- Both final states of a sampled block pair. -/
def blockPairEnd (m : ℕ) (b : BlockPair E m) : E × E :=
  (blockEnd m b.1, blockEnd m b.2)

theorem measurable_blockPairStart (m : ℕ) : Measurable (blockPairStart (E := E) m) :=
  ((measurable_blockStart m).comp measurable_fst).prodMk
    ((measurable_blockStart m).comp measurable_snd)

theorem measurable_blockPairEnd (m : ℕ) : Measurable (blockPairEnd (E := E) m) :=
  ((measurable_blockEnd m).comp measurable_fst).prodMk
    ((measurable_blockEnd m).comp measurable_snd)

variable [StandardBorelSpace E]

section ConditionalBridges

variable [Nonempty E]

private theorem measurable_pair_diag {A : Type} [MeasurableSpace A] :
    Measurable (Function.diag : A → A × A) :=
  measurable_id.prodMk measurable_id

abbrev BoundaryPair (E : Type) := (E × E) × (E × E)

private def leftBridge (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    Kernel (BoundaryPair E) (Block E m) :=
  (conditionalBlock K m).comap (fun p => (p.1.1, p.2.1))
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))

private def rightBridge (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    Kernel (BoundaryPair E) (Block E m) :=
  (conditionalBlock K m).comap (fun p => (p.1.2, p.2.2))
    ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))

omit [Nonempty E] in
private theorem measurable_equalStarts :
    MeasurableSet {p : BoundaryPair E | p.1.1 = p.1.2} :=
  measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)

/-- Conditional on the two boundary pairs, use the same bridge after meeting
and independent bridges otherwise. -/
def pairedConditionalBlock (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    Kernel (BoundaryPair E) (BlockPair E m) := by
  classical
  exact Kernel.piecewise measurable_equalStarts ((leftBridge K m).map Function.diag)
    (leftBridge K m ×ₖ rightBridge K m)

instance (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) :
    IsMarkovKernel (pairedConditionalBlock K m) := by
  classical
  let _ : IsMarkovKernel (leftBridge K m) := by unfold leftBridge; infer_instance
  let _ : IsMarkovKernel (rightBridge K m) := by unfold rightBridge; infer_instance
  let _ : IsMarkovKernel ((leftBridge K m).map Function.diag) :=
    Kernel.IsMarkovKernel.map _ (measurable_pair_diag (A := Block E m))
  unfold pairedConditionalBlock
  infer_instance

theorem pairedConditionalBlock_equal (K : Kernel E E) [IsMarkovKernel K] (m : ℕ)
    (p : BoundaryPair E) (hp : p.1.1 = p.1.2) :
    pairedConditionalBlock K m p = (conditionalBlock K m (p.1.1, p.2.1)).map Function.diag := by
  classical
  unfold pairedConditionalBlock
  rw [Kernel.piecewise_apply,
    ite_eq_left (show p ∈ {p : BoundaryPair E | p.1.1 = p.1.2} from hp),
    Kernel.map_apply _ (measurable_pair_diag (A := Block E m))]
  rfl

theorem pairedConditionalBlock_unequal (K : Kernel E E) [IsMarkovKernel K] (m : ℕ)
    (p : BoundaryPair E) (hp : p.1.1 ≠ p.1.2) :
    pairedConditionalBlock K m p = (conditionalBlock K m (p.1.1, p.2.1)).prod
      (conditionalBlock K m (p.1.2, p.2.2)) := by
  classical
  let _ : IsMarkovKernel (leftBridge K m) := by unfold leftBridge; infer_instance
  let _ : IsMarkovKernel (rightBridge K m) := by unfold rightBridge; infer_instance
  unfold pairedConditionalBlock
  rw [Kernel.piecewise_apply,
    ite_eq_right (show p ∉ {p : BoundaryPair E | p.1.1 = p.1.2} from hp), Kernel.prod_apply]
  rfl

theorem pairedConditionalBlock_map_fst (K : Kernel E E) [IsMarkovKernel K] (m : ℕ)
    (p : BoundaryPair E) :
    (pairedConditionalBlock K m p).map Prod.fst = conditionalBlock K m (p.1.1, p.2.1) := by
  by_cases hp : p.1.1 = p.1.2
  · rw [pairedConditionalBlock_equal K m p hp,
      Measure.map_map measurable_fst (measurable_pair_diag (A := Block E m))]
    exact Measure.map_id
  · rw [pairedConditionalBlock_unequal K m p hp, Measure.map_fst_prod, measure_univ, one_smul]

theorem pairedConditionalBlock_map_snd (K : Kernel E E) [IsMarkovKernel K] (m : ℕ)
    (p : BoundaryPair E) (hp : p.1.1 = p.1.2 → p.2.1 = p.2.2) :
    (pairedConditionalBlock K m p).map Prod.snd = conditionalBlock K m (p.1.2, p.2.2) := by
  by_cases hp' : p.1.1 = p.1.2
  · rw [pairedConditionalBlock_equal K m p hp',
      Measure.map_map measurable_snd (measurable_pair_diag (A := Block E m))]
    change (conditionalBlock K m (p.1.1, p.2.1)).map id = conditionalBlock K m (p.1.2, p.2.2)
    rw [Measure.map_id, hp', hp hp']
  · rw [pairedConditionalBlock_unequal K m p hp', Measure.map_snd_prod, measure_univ, one_smul]

/-- Draw the coupled endpoints, then fill in both finite blocks. -/
def pairedBlock (K : Kernel E E) [IsMarkovKernel K] (m : ℕ)
    (L : Kernel (E × E) (E × E)) : Kernel (E × E) (BlockPair E m) :=
  (L ⊗ₖ pairedConditionalBlock K m).snd

instance (K : Kernel E E) [IsMarkovKernel K] (m : ℕ)
    (L : Kernel (E × E) (E × E)) [IsMarkovKernel L] : IsMarkovKernel (pairedBlock K m L) := by
  unfold pairedBlock
  infer_instance

section CoupledEndpoints

variable (K : Kernel E E) [IsMarkovKernel K] (m : ℕ)
variable (L : Kernel (E × E) (E × E)) [IsMarkovKernel L]

omit [Nonempty E] [IsMarkovKernel K] [IsMarkovKernel L] in
private theorem coupledEndpoints_ae_equal (z : E × E)
    (hSync : z.1 = z.2 → L z = ((K ^ m) z.1).map Function.diag) :
    ∀ᵐ w ∂L z, z.1 = z.2 → w.1 = w.2 := by
  by_cases hz : z.1 = z.2
  · rw [hSync hz]
    have hEq : MeasurableSet {w : E × E | w.1 = w.2} :=
      measurableSet_eq_fun measurable_fst measurable_snd
    have h : ∀ᵐ w ∂((K ^ m) z.1).map Function.diag, w.1 = w.2 :=
      (ae_map_iff (measurable_pair_diag (A := E)).aemeasurable hEq).mpr
        (Filter.Eventually.of_forall fun _ : E => rfl)
    exact h.mono fun _ hw _ => hw
  · exact Filter.Eventually.of_forall fun _ he => (hz he).elim

private theorem pairedBlock_map_coordinate (z : E × E) (x : E)
    (f : E × E → E) (hf : Measurable f) (g : BlockPair E m → Block E m) (hg : Measurable g)
    (hEndpoint : (L z).map f = (K ^ m) x)
    (hBridge : ∀ᵐ w ∂L z,
      (pairedConditionalBlock K m (z, w)).map g = conditionalBlock K m (x, f w)) :
    (pairedBlock K m L z).map g = homogeneousBlock K m x := by
  rw [pairedBlock, Kernel.snd_apply]
  change (((L ⊗ₖ pairedConditionalBlock K m) z).snd).map g = _
  rw [Kernel.compProd_apply_eq_compProd_sectR, Measure.snd_compProd, Measure.map_comp _ _ hg]
  have hBind := Measure.comp_congr (μ := L z)
    (κ := ((pairedConditionalBlock K m).sectR z).map g)
    (η := ((conditionalBlock K m).sectR x).comap f hf) (by
      filter_upwards [hBridge] with w hw
      rw [Kernel.map_apply _ hg, Kernel.sectR_apply, Kernel.comap_apply, Kernel.sectR_apply]
      exact hw)
  rw [hBind, ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, hEndpoint, conditionalBlock_recovers_block]

theorem pairedBlock_map_fst (z : E × E) (hEndpoint : (L z).map Prod.fst = (K ^ m) z.1) :
    (pairedBlock K m L z).map Prod.fst = homogeneousBlock K m z.1 :=
  pairedBlock_map_coordinate K m L z z.1 Prod.fst measurable_fst Prod.fst measurable_fst hEndpoint
    (Filter.Eventually.of_forall fun w => pairedConditionalBlock_map_fst K m (z, w))

theorem pairedBlock_map_snd (z : E × E) (hEndpoint : (L z).map Prod.snd = (K ^ m) z.2)
    (hSync : z.1 = z.2 → L z = ((K ^ m) z.1).map Function.diag) :
    (pairedBlock K m L z).map Prod.snd = homogeneousBlock K m z.2 :=
  pairedBlock_map_coordinate K m L z z.2 Prod.snd measurable_snd Prod.snd measurable_snd hEndpoint
    ((coupledEndpoints_ae_equal K m L z hSync).mono fun w hw =>
      pairedConditionalBlock_map_snd K m (z, w) hw)

omit [IsMarkovKernel L] in
/-- The block-pair law has the chosen start and realizes the sampled endpoint pair. -/
theorem pairedBlock_joint_ae_graph (z : E × E)
    (h₁ : (L z).map Prod.fst = (K ^ m) z.1) (h₂ : (L z).map Prod.snd = (K ^ m) z.2)
    (hSync : z.1 = z.2 → L z = ((K ^ m) z.1).map Function.diag) :
    ∀ᵐ p ∂(L ⊗ₖ pairedConditionalBlock K m) z,
      blockPairStart m p.2 = z ∧ blockPairEnd m p.2 = p.1 := by
  let p := fun w : (E × E) × BlockPair E m =>
    blockPairStart m w.2 = z ∧ blockPairEnd m w.2 = w.1
  have hp : MeasurableSet {w | p w} :=
    (measurableSet_eq_fun ((measurable_blockPairStart m).comp measurable_snd)
      measurable_const).inter
      (measurableSet_eq_fun ((measurable_blockPairEnd m).comp measurable_snd) measurable_fst)
  apply Kernel.ae_compProd_of_ae_ae hp
  filter_upwards [conditionalBlock_ae_paired_graph K m z (L z) h₁ h₂,
    coupledEndpoints_ae_equal K m L z hSync] with w hw hEq
  have hFirst := hw.1
  have hSecond := hw.2
  rw [← pairedConditionalBlock_map_fst K m (z, w)] at hFirst
  rw [← pairedConditionalBlock_map_snd K m (z, w) hEq] at hSecond
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hFirst,
    ae_of_ae_map measurable_snd.aemeasurable hSecond] with b hb₁ hb₂
  exact ⟨Prod.ext hb₁.1 hb₂.1, Prod.ext hb₁.2 hb₂.2⟩

theorem pairedBlock_map_end (z : E × E)
    (h₁ : (L z).map Prod.fst = (K ^ m) z.1) (h₂ : (L z).map Prod.snd = (K ^ m) z.2)
    (hSync : z.1 = z.2 → L z = ((K ^ m) z.1).map Function.diag) :
    (pairedBlock K m L z).map (blockPairEnd m) = L z := by
  rw [pairedBlock, Kernel.snd_apply, Measure.map_map (measurable_blockPairEnd m) measurable_snd]
  calc
    _ = ((L ⊗ₖ pairedConditionalBlock K m) z).map Prod.fst :=
      Measure.map_congr ((pairedBlock_joint_ae_graph K m L z h₁ h₂ hSync).mono fun _ h => h.2)
    _ = L z := by rw [← Kernel.fst_apply, Kernel.fst_compProd]

omit [IsMarkovKernel L] in
theorem pairedBlock_ae_start (z : E × E)
    (h₁ : (L z).map Prod.fst = (K ^ m) z.1) (h₂ : (L z).map Prod.snd = (K ^ m) z.2)
    (hSync : z.1 = z.2 → L z = ((K ^ m) z.1).map Function.diag) :
    ∀ᵐ b ∂pairedBlock K m L z, blockPairStart m b = z := by
  rw [pairedBlock, Kernel.snd_apply]
  have hStart : MeasurableSet {b : BlockPair E m | blockPairStart m b = z} :=
    measurableSet_eq_fun (measurable_blockPairStart m) measurable_const
  exact (ae_map_iff measurable_snd.aemeasurable hStart).mpr
    ((pairedBlock_joint_ae_graph K m L z h₁ h₂ hSync).mono fun _ h => h.1)

omit [IsMarkovKernel L] in
theorem pairedBlock_ae_equal (z : E × E) (hz : z.1 = z.2) :
    ∀ᵐ b ∂pairedBlock K m L z, b.1 = b.2 := by
  rw [pairedBlock, Kernel.snd_apply]
  have hEqual : MeasurableSet {b : BlockPair E m | b.1 = b.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  apply (ae_map_iff measurable_snd.aemeasurable hEqual).mpr
  apply Kernel.ae_compProd_of_ae_ae (measurable_snd hEqual)
  refine Filter.Eventually.of_forall fun w => ?_
  rw [pairedConditionalBlock_equal K m (z, w) hz]
  exact (ae_map_iff (measurable_pair_diag (A := Block E m)).aemeasurable hEqual).mpr
    (Filter.Eventually.of_forall fun _ => rfl)

end CoupledEndpoints

end ConditionalBridges

set_option maxHeartbeats 800000 in
-- Elaborating the joint finite-prefix laws requires extra reduction of trajectory kernels.
/-- Ionescu–Tulcea assigns measure one to all seams of an iterated block law
whose first coordinate starts at the parameter of the law. -/
theorem blockTrajectory_ae_seams (m : ℕ) (M : Kernel (E × E) (BlockPair E m)) [IsMarkovKernel M]
    (μ : Measure (BlockPair E m)) [IsProbabilityMeasure μ]
    (hStart : ∀ z : E × E, ∀ᵐ b ∂M z, blockPairStart m b = z) :
    ∀ᵐ b ∂Kernel.trajMeasure μ
        (stationaryHistoryKernel (M.comap (blockPairEnd m) (measurable_blockPairEnd m))),
      ∀ n : ℕ, blockPairStart m (b (n + 1)) = blockPairEnd m (b n) := by
  let κ := stationaryHistoryKernel (M.comap (blockPairEnd m) (measurable_blockPairEnd m))
  let Q : Measure (ℕ → BlockPair E m) := Kernel.trajMeasure (X := fun _ => BlockPair E m) μ κ
  refine ae_all_iff.mpr fun n => ?_
  let p := fun w : Block (BlockPair E m) n × BlockPair E m =>
    blockPairStart m w.2 = blockPairEnd m (historyEndState n w.1)
  have hp : MeasurableSet {w | p w} :=
    measurableSet_eq_fun ((measurable_blockPairStart m).comp measurable_snd)
      ((measurable_blockPairEnd m).comp ((measurable_pi_apply _).comp measurable_fst))
  have hJoint : ∀ᵐ w ∂((Q.map (frestrictLe n)) ⊗ₘ κ n), p w := by
    apply Measure.ae_compProd_of_ae_ae hp
    exact Filter.Eventually.of_forall fun w => hStart (blockPairEnd m (historyEndState n w))
  have hStep : (Q.map (frestrictLe n)) ⊗ₘ κ n =
      Q.map (fun b => (frestrictLe n b, b (n + 1))) :=
    Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ => BlockPair E m) (κ := κ) (μ₀ := μ) (a := n)
  rw [hStep] at hJoint
  have hMap : Measurable (fun b : ℕ → BlockPair E m => (frestrictLe n b, b (n + 1))) :=
    (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))
  have hSeam : ∀ᵐ b ∂Q, blockPairStart m (b (n + 1)) = blockPairEnd m (b n) :=
    ae_of_ae_map hMap.aemeasurable hJoint
  simpa only [Q, κ] using hSeam

end PairedBlock

section TrajectoryLaw

variable {A B E : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace E]

def pathNext (n : ℕ) (x : ℕ → A) : Block A n × A := (frestrictLe n x, x (n + 1))

private theorem measurable_pathNext (n : ℕ) : Measurable (pathNext (A := A) n) :=
  (measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1))

private def extendPrefix (n : ℕ) (p : Block A n × A) : Block A (n + 1) :=
  IicProdIoc (X := fun _ => A) n (n + 1)
    (p.1, (MeasurableEquiv.piSingleton (X := fun _ => A) n) p.2)

private theorem measurable_extendPrefix (n : ℕ) : Measurable (extendPrefix (A := A) n) :=
  measurable_IicProdIoc.comp (measurable_fst.prodMk
    ((MeasurableEquiv.piSingleton (X := fun _ => A) n).measurable.comp measurable_snd))

private theorem extendPrefix_pathNext (n : ℕ) :
    extendPrefix (A := A) n ∘ pathNext n = frestrictLe (n + 1) := by
  funext x j
  have hj := Finset.mem_Iic.mp j.property
  classical
  change IicProdIoc (X := fun _ => A) n (n + 1)
    (frestrictLe n x, (MeasurableEquiv.piSingleton (X := fun _ => A) n) (x (n + 1))) j = x j.val
  by_cases h : j.val ≤ n
  · simp only [IicProdIoc_def, h, dite_true, frestrictLe_apply]
  · have hLast (i : Finset.Ioc n (n + 1)) :
        MeasurableEquiv.piSingleton (X := fun _ : ℕ => A) n (x (n + 1)) i = x (n + 1) := by
      cases Nat.mem_Ioc_succ' i
      rfl
    simp only [IicProdIoc_def, h, dite_false, hLast]
    rw [show j.val = n + 1 by omega]

private theorem frestrictLe_zero_eq_eval :
    (frestrictLe 0 : (ℕ → A) → Block A 0) =
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => A)).symm ∘ (fun x => x 0) := by
  funext x i
  have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.property)
  change x i.val = x 0
  rw [hi]

/-- A trajectory's time-zero law is its initial measure. -/
theorem trajMeasure_map_zero (μ : Measure A)
    (κ : (n : ℕ) → Kernel (Block A n) A) [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ => A) μ κ).map (fun x => x 0) = μ := by
  let e := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => A))
  have hEval : (fun x : ℕ → A => x 0) = e ∘ frestrictLe 0 := by
    funext x
    simp only [frestrictLe_zero_eq_eval, Function.comp_apply, e, MeasurableEquiv.apply_symm_apply]
  rw [hEval, ← Measure.map_map e.measurable (measurable_frestrictLe 0),
    Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map e.measurable e.symm.measurable]
  have hId : (e : Block A 0 → A) ∘ e.symm = id := funext e.apply_symm_apply
  rw [hId, Measure.map_id]

/-- The exact history/next-state joint laws determine a probability trajectory law. -/
theorem measure_eq_trajMeasure_of_next (μ : Measure (ℕ → A)) [IsProbabilityMeasure μ]
    (μ₀ : Measure A) [IsProbabilityMeasure μ₀]
    (κ : (n : ℕ) → Kernel (Block A n) A) [∀ n, IsMarkovKernel (κ n)]
    (hInit : μ.map (fun x => x 0) = μ₀)
    (hNext : ∀ n : ℕ, μ.map (pathNext n) = (μ.map (frestrictLe n)) ⊗ₘ κ n) :
    μ = Kernel.trajMeasure (X := fun _ => A) μ₀ κ := by
  apply trajectory_measure_ext_by_prefix
  intro n
  induction n with
  | zero =>
    rw [frestrictLe_zero_eq_eval, ← Measure.map_map, ← Measure.map_map, hInit,
      trajMeasure_map_zero μ₀ κ]
    all_goals fun_prop
  | succ n ih =>
    rw [← extendPrefix_pathNext n,
      ← Measure.map_map (measurable_extendPrefix n) (measurable_pathNext n),
      ← Measure.map_map (measurable_extendPrefix n) (measurable_pathNext n),
      hNext n, ih]
    exact congrArg (fun ρ : Measure (Block A n × A) => ρ.map (extendPrefix n))
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => A) (κ := κ) (μ₀ := μ₀) (a := n))

private theorem map_compProd_coordinates
    (μ : Measure A) [SFinite μ] (κ : Kernel A B) [IsMarkovKernel κ]
    {A' B' : Type} [MeasurableSpace A'] [MeasurableSpace B']
    (η : Kernel A' B') [IsMarkovKernel η]
    (f : A → A') (g : B → B') (hf : Measurable f) (hg : Measurable g)
    (hκ : κ.map g = η.comap f hf) :
    (μ ⊗ₘ κ).map (Prod.map f g) = (μ.map f) ⊗ₘ η := by
  rw [Measure.compProd_eq_comp_prod, Measure.map_comp _ _ (hf.prodMap hg),
    ← Kernel.map_prod_map _ _ hf hg, hκ, Kernel.id_map hf, ← Kernel.id_comap hf,
    ← Kernel.comap_prod _ _ hf, ← Kernel.comp_deterministic_eq_comap,
    ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]
  have : SFinite (μ.map f) := by infer_instance
  rw [Measure.compProd_eq_comp_prod]

/-- A measurable projection of a Markov chain is the original Markov law
of the projected kernel once every row has the stipulated projection. -/
theorem trajMeasure_map_statewise (μ : Measure A) [IsProbabilityMeasure μ]
    (K : Kernel A A) [IsMarkovKernel K] (L : Kernel B B) [IsMarkovKernel L]
    (f : A → B) (hf : Measurable f) (hKL : ∀ x : A, (K x).map f = L (f x)) :
    (Kernel.trajMeasure (X := fun _ => A) μ (stationaryHistoryKernel K)).map (fun x n => f (x n)) =
      Kernel.trajMeasure (X := fun _ => B) (μ.map f) (stationaryHistoryKernel L) := by
  let P := Kernel.trajMeasure (X := fun _ => A) μ (stationaryHistoryKernel K)
  let mapPath (x : ℕ → A) (n : ℕ) := f (x n)
  have hPath : Measurable mapPath := Measurable.of_eval fun n => hf.comp (measurable_pi_apply n)
  let _ : IsProbabilityMeasure (P.map mapPath) :=
    (Measure.isProbabilityMeasure_map_iff hPath.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  apply measure_eq_trajMeasure_of_next
  · rw [Measure.map_map (measurable_pi_apply 0) hPath]
    change P.map (f ∘ fun x => x 0) = μ.map f
    rw [← Measure.map_map hf (measurable_pi_apply 0), trajMeasure_map_zero μ]
  · intro n
    let mapPrefix (p : Block A n) (i : Finset.Iic n) := f (p i)
    have hPrefix : Measurable mapPrefix :=
      Measurable.of_eval fun i => hf.comp (measurable_pi_apply i)
    let κ := stationaryHistoryKernel K n
    let η := stationaryHistoryKernel L n
    have hκ : κ.map f = η.comap mapPrefix hPrefix := by
      apply Kernel.ext
      intro p
      rw [Kernel.map_apply _ hf, Kernel.comap_apply]
      exact hKL (historyEndState n p)
    rw [Measure.map_map (measurable_pathNext n) hPath,
      Measure.map_map (measurable_frestrictLe n) hPath]
    change P.map (Prod.map mapPrefix f ∘ pathNext n) =
      P.map (mapPrefix ∘ frestrictLe n) ⊗ₘ η
    have hJoint : P.map (pathNext n) = (P.map (frestrictLe n)) ⊗ₘ κ :=
      (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ => A) (κ := stationaryHistoryKernel K) (μ₀ := μ) (a := n)).symm
    rw [← Measure.map_map (hPrefix.prodMap hf) (measurable_pathNext n),
      ← Measure.map_map hPrefix (measurable_frestrictLe n), hJoint]
    have : IsProbabilityMeasure (P.map (frestrictLe n)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_frestrictLe n).aemeasurable).mpr inferInstance
    exact map_compProd_coordinates _ κ η mapPrefix f hPrefix hf hκ

/-- Read the actual path in consecutive, closed blocks of length `m`. -/
def readBlocks (m : ℕ) (x : ℕ → E) (n : ℕ) (i : Finset.Iic m) : E := x (m * n + i.val)

theorem measurable_readBlocks (m : ℕ) : Measurable (readBlocks (E := E) m) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

/-- The Markov step in the space of full blocks. -/
def blockStep (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) : Kernel (Block E m) (Block E m) :=
  (homogeneousBlock K m).comap (blockEnd m) (measurable_blockEnd m)

instance (K : Kernel E E) [IsMarkovKernel K] (m : ℕ) : IsMarkovKernel (blockStep K m) := by
  unfold blockStep
  infer_instance

private theorem homogeneousTrajectory_comp (K : Kernel E E) [IsMarkovKernel K] (μ : Measure E) :
    homogeneousTrajectory K ∘ₘ μ =
      Kernel.trajMeasure (X := fun _ => E) μ (stationaryHistoryKernel K) := by
  rw [homogeneousTrajectory, ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, Kernel.trajMeasure]
  rfl

private def prefixBlocks (m n : ℕ) (p : Block E (m * (n + 1)))
    (j : Finset.Iic n) (i : Finset.Iic m) : E :=
  p ⟨m * j.val + i.val, Finset.mem_Iic.2 (by
    rw [Nat.mul_succ]
    exact Nat.add_le_add (Nat.mul_le_mul_left m (Finset.mem_Iic.mp j.property))
      (Finset.mem_Iic.mp i.property))⟩

private theorem measurable_prefixBlocks (m n : ℕ) : Measurable (prefixBlocks (E := E) m n) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ => measurable_pi_apply _

/-- Consecutive closed blocks of the actual path have the Markov law of the
actual homogeneous block kernel sampled from each preceding end. -/
theorem trajMeasure_map_readBlocks (K : Kernel E E) [IsMarkovKernel K]
    (μ : Measure E) [IsProbabilityMeasure μ] (m : ℕ) :
    (Kernel.trajMeasure (X := fun _ => E) μ (stationaryHistoryKernel K)).map (readBlocks m) =
      Kernel.trajMeasure (X := fun _ => Block E m) (homogeneousBlock K m ∘ₘ μ)
        (stationaryHistoryKernel (blockStep K m)) := by
  let P := Kernel.trajMeasure (X := fun _ => E) μ (stationaryHistoryKernel K)
  let _ : IsProbabilityMeasure (P.map (readBlocks m)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_readBlocks m).aemeasurable).mpr inferInstance
  apply measure_eq_trajMeasure_of_next
  · rw [Measure.map_map (measurable_pi_apply 0) (measurable_readBlocks m)]
    have hZero : (fun b : ℕ → Block E m => b 0) ∘ readBlocks m = frestrictLe m := by
      funext x i
      change x (m * 0 + i.val) = x i.val
      simp
    rw [hZero]
    change (Kernel.trajMeasure (X := fun _ => E) μ
      (stationaryHistoryKernel K)).map (frestrictLe m) = _
    rw [← homogeneousTrajectory_comp K μ, Measure.map_comp _ _ (measurable_frestrictLe m)]
    rfl
  · intro n
    let a := m * (n + 1)
    let C := prefixBlocks (E := E) m n
    let pTail := fun x : ℕ → E => (frestrictLe a x, trajectoryTail a x)
    have hTail : Measurable pTail := (measurable_frestrictLe a).prodMk (measurable_trajectoryTail a)
    have hEndState : Measurable (historyEndState (E := E) a) := measurable_pi_apply _
    let J := (homogeneousTrajectory K).comap (historyEndState a) hEndState
    let _ : IsMarkovKernel J := Kernel.IsMarkovKernel.comap (homogeneousTrajectory K) hEndState
    let η := stationaryHistoryKernel (blockStep K m) n
    have hJ : J.map (frestrictLe m) = η.comap C (measurable_prefixBlocks m n) := by
      apply Kernel.ext
      intro p
      rw [Kernel.map_apply _ (measurable_frestrictLe m), Kernel.comap_apply]
      have hLast : blockEnd m (historyEndState n (C p)) = historyEndState a p := by
        change p ⟨m * n + m, _⟩ = p ⟨m * (n + 1), _⟩
        have hSub : (⟨m * n + m, by simp [a, Nat.mul_succ]⟩ : Finset.Iic a) =
            ⟨m * (n + 1), by simp [a]⟩ := Subtype.ext (Nat.mul_succ m n).symm
        exact congrArg p hSub
      change (homogeneousTrajectory K (historyEndState a p)).map (frestrictLe m) =
        homogeneousBlock K m (blockEnd m (historyEndState n (C p)))
      rw [hLast, homogeneousBlock, Kernel.map_apply _ (measurable_frestrictLe m)]
    have hJoint : P.map pTail = (P.map (frestrictLe a)) ⊗ₘ J :=
      trajMeasure_map_history_tail K μ a
    rw [Measure.map_map (measurable_pathNext n) (measurable_readBlocks m),
      Measure.map_map (measurable_frestrictLe n) (measurable_readBlocks m)]
    change P.map (Prod.map C (frestrictLe m) ∘ pTail) =
      (P.map (C ∘ frestrictLe a)) ⊗ₘ η
    rw [← Measure.map_map ((measurable_prefixBlocks m n).prodMap (measurable_frestrictLe m)) hTail,
      ← Measure.map_map (measurable_prefixBlocks m n) (measurable_frestrictLe a), hJoint]
    have : IsProbabilityMeasure (P.map (frestrictLe a)) :=
      (Measure.isProbabilityMeasure_map_iff
        (measurable_frestrictLe a).aemeasurable).mpr inferInstance
    exact map_compProd_coordinates _ J η C (frestrictLe m) (measurable_prefixBlocks m n)
      (measurable_frestrictLe m) hJ

/-- Recover the original time coordinate by Euclidean division. -/
def stitchPath (m : ℕ) (hm : 0 < m) (b : ℕ → Block E m) (n : ℕ) : E :=
  b (n / m) ⟨n % m, Finset.mem_Iic.2 (Nat.le_of_lt (Nat.mod_lt n hm))⟩

theorem measurable_stitchPath (m : ℕ) (hm : 0 < m) : Measurable (stitchPath (E := E) m hm) :=
  Measurable.of_eval fun n => (measurable_pi_apply _).comp (measurable_pi_apply (n / m))

omit [MeasurableSpace E] in
theorem stitchPath_readBlocks (m : ℕ) (hm : 0 < m) :
    stitchPath (E := E) m hm ∘ readBlocks m = id := by
  funext x n
  change x (m * (n / m) + n % m) = x n
  rw [Nat.add_comm, Nat.mod_add_div]

end TrajectoryLaw

section FullCoupling

variable {A B C D E : Type} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D] [MeasurableSpace E]

private theorem map_kernel_measure (μ : Measure A) (M : Kernel A B) (N : Kernel C D)
    (f : A → C) (g : B → D) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, (M x).map g = N (f x)) :
    (M ∘ₘ μ).map g = N ∘ₘ (μ.map f) := by
  have hMap : M.map g = N.comap f hf := by
    apply Kernel.ext
    intro x
    rw [Kernel.map_apply _ hg, Kernel.comap_apply]
    exact h x
  rw [Measure.map_comp _ _ hg, hMap, ← Kernel.comp_deterministic_eq_comap,
    ← Measure.comp_assoc, Measure.deterministic_comp_eq_map]

private theorem trajMeasure_map_at (μ : Measure A) (K : Kernel A A) [IsMarkovKernel K] (n : ℕ) :
    (Kernel.trajMeasure (X := fun _ => A) μ (stationaryHistoryKernel K)).map (fun x => x n) =
      (K ^ n) ∘ₘ μ := by
  change (Kernel.trajMeasure (X := fun _ => A) μ (stationaryHistoryKernel K)).map
    ((fun x : ℕ → A => x 0) ∘ trajectoryTail n) = _
  rw [← Measure.map_map (measurable_pi_apply 0) (measurable_trajectoryTail n),
    trajMeasure_map_trajectoryTail, trajMeasure_map_zero]

private theorem ae_kernel_measure (μ : Measure A) (K : Kernel A B) {p : B → Prop}
    (hp : MeasurableSet {b | p b}) (h : ∀ a, ∀ᵐ b ∂K a, p b) :
    ∀ᵐ b ∂K ∘ₘ μ, p b := by
  simp only [ae_iff] at h ⊢
  have hpCompl : MeasurableSet {b | ¬p b} := hp.compl
  rw [Measure.bind_apply hpCompl (Kernel.aemeasurable K)]
  exact lintegral_eq_zero_of_ae_eq_zero (Filter.Eventually.of_forall h)

private theorem measurableSet_imp {p q : A → Prop}
    (hp : MeasurableSet {a | p a}) (hq : MeasurableSet {a | q a}) :
    MeasurableSet {a | p a → q a} := by
  classical
  have h : {a | p a → q a} = {a | p a}ᶜ ∪ {a | q a} := by
    ext a
    by_cases ha : p a <;> simp [ha]
  rw [h]
  exact hp.compl.union hq

private def pairBlockStep (m : ℕ) (M : Kernel (E × E) (BlockPair E m)) :
    Kernel (BlockPair E m) (BlockPair E m) :=
  M.comap (blockPairEnd m) (measurable_blockPairEnd m)

private instance (m : ℕ) (M : Kernel (E × E) (BlockPair E m)) [IsMarkovKernel M] :
    IsMarkovKernel (pairBlockStep m M) := by
  unfold pairBlockStep
  infer_instance

private def pairBlockPathLaw (m : ℕ) (M : Kernel (E × E) (BlockPair E m)) [IsMarkovKernel M]
    (μ : Measure (E × E)) : Measure (ℕ → BlockPair E m) :=
  Kernel.trajMeasure (X := fun _ => BlockPair E m) (M ∘ₘ μ)
    (stationaryHistoryKernel (pairBlockStep m M))

private instance (m : ℕ) (M : Kernel (E × E) (BlockPair E m)) [IsMarkovKernel M]
    (μ : Measure (E × E)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (pairBlockPathLaw m M μ) := by
  unfold pairBlockPathLaw
  infer_instance

private def stitchPair (m : ℕ) (hm : 0 < m) (b : ℕ → BlockPair E m) : (ℕ → E) × (ℕ → E) :=
  (stitchPath m hm (fun n => (b n).1), stitchPath m hm (fun n => (b n).2))

private theorem measurable_stitchPair (m : ℕ) (hm : 0 < m) :
    Measurable (stitchPair (E := E) m hm) :=
  ((measurable_stitchPath m hm).comp
    (Measurable.of_eval fun n => measurable_fst.comp (measurable_pi_apply n))).prodMk
    ((measurable_stitchPath m hm).comp
      (Measurable.of_eval fun n => measurable_snd.comp (measurable_pi_apply n)))

omit [MeasurableSpace E] in
private theorem stitchPath_boundary (m : ℕ) (hm : 0 < m) (b : ℕ → Block E m) (i : ℕ) :
    stitchPath m hm b (m * i) = blockStart m (b i) := by
  have hDiv : m * i / m = i := Nat.mul_div_cancel_left i hm
  have hMod : m * i % m = 0 := by simp
  have hIndex :
      (⟨m * i % m, Finset.mem_Iic.2 (Nat.le_of_lt (Nat.mod_lt (m * i) hm))⟩ : Finset.Iic m) =
      ⟨0, Finset.mem_Iic.2 (Nat.zero_le m)⟩ := Subtype.ext hMod
  unfold stitchPath blockStart
  rw [hDiv, hIndex]

private theorem pairBlockPathLaw_stitch_marginal (K : Kernel E E) [IsMarkovKernel K]
    (m : ℕ) (hm : 0 < m) (M : Kernel (E × E) (BlockPair E m)) [IsMarkovKernel M]
    (μ : Measure (E × E)) [IsProbabilityMeasure μ] (ν : Measure E) [IsProbabilityMeasure ν]
    (f : E × E → E) (g : BlockPair E m → Block E m) (hf : Measurable f) (hg : Measurable g)
    (hInit : μ.map f = ν) (hEnd : ∀ b, f (blockPairEnd m b) = blockEnd m (g b))
    (hM : ∀ z, (M z).map g = homogeneousBlock K m (f z)) :
    (pairBlockPathLaw m M μ).map (fun b => stitchPath m hm (fun n => g (b n))) =
      Kernel.trajMeasure (X := fun _ => E) ν (stationaryHistoryKernel K) := by
  let mapPath (b : ℕ → BlockPair E m) (n : ℕ) := g (b n)
  have hPath : Measurable mapPath := Measurable.of_eval fun n => hg.comp (measurable_pi_apply n)
  have hStep (b : BlockPair E m) : ((pairBlockStep m M) b).map g = (blockStep K m) (g b) := by
    change (M (blockPairEnd m b)).map g = homogeneousBlock K m (blockEnd m (g b))
    rw [hM, hEnd]
  change (pairBlockPathLaw m M μ).map (stitchPath m hm ∘ mapPath) = _
  rw [← Measure.map_map (measurable_stitchPath m hm) hPath, pairBlockPathLaw,
    trajMeasure_map_statewise (M ∘ₘ μ) (pairBlockStep m M) (blockStep K m) g hg hStep,
    map_kernel_measure μ M (homogeneousBlock K m) f g hf hg hM, hInit,
    ← trajMeasure_map_readBlocks K ν m,
    Measure.map_map (measurable_stitchPath m hm) (measurable_readBlocks m),
    stitchPath_readBlocks, Measure.map_id]

private theorem pairBlockPathLaw_boundaries [StandardBorelSpace E]
    (m : ℕ) (M : Kernel (E × E) (BlockPair E m)) [IsMarkovKernel M]
    (L : Kernel (E × E) (E × E)) [IsMarkovKernel L]
    (μ : Measure (E × E)) [IsProbabilityMeasure μ]
    (hStart : ∀ z, ∀ᵐ b ∂M z, blockPairStart m b = z)
    (hEnd : ∀ z, (M z).map (blockPairEnd m) = L z) (i : ℕ) :
    (pairBlockPathLaw m M μ).map (fun b => blockPairStart m (b i)) = (L ^ i) ∘ₘ μ := by
  let Q := pairBlockPathLaw m M μ
  let U := Kernel.trajMeasure (X := fun _ => E × E) (L ∘ₘ μ) (stationaryHistoryKernel L)
  have hU : Q.map (fun b n => blockPairEnd m (b n)) = U := by
    unfold Q pairBlockPathLaw U
    have hStep (b : BlockPair E m) :
        ((pairBlockStep m M) b).map (blockPairEnd m) = L (blockPairEnd m b) :=
      hEnd (blockPairEnd m b)
    rw [trajMeasure_map_statewise (M ∘ₘ μ) (pairBlockStep m M) L
      (blockPairEnd m) (measurable_blockPairEnd m) hStep,
      map_kernel_measure μ M L id (blockPairEnd m) measurable_id (measurable_blockPairEnd m) hEnd,
      Measure.map_id]
  cases i with
  | zero =>
    change Q.map (blockPairStart m ∘ fun b => b 0) = _
    dsimp only [Q]
    rw [← Measure.map_map (measurable_blockPairStart m) (measurable_pi_apply 0), pairBlockPathLaw,
      trajMeasure_map_zero, map_kernel_measure μ M Kernel.id id (blockPairStart m)
        measurable_id (measurable_blockPairStart m) (by
          intro z
          rw [Kernel.id_apply]
          calc
            _ = (M z).map (fun _ => z) := Measure.map_congr (hStart z)
            _ = _ := by simp only [Measure.map_const, measure_univ, one_smul, id_eq]),
      Measure.map_id, pow_zero, show (1 : Kernel (E × E) (E × E)) = Kernel.id from rfl,
      Measure.id_comp]
  | succ i =>
    have hSeam := blockTrajectory_ae_seams m M (M ∘ₘ μ) hStart
    calc
      Q.map (fun b => blockPairStart m (b (i + 1))) = Q.map (fun b => blockPairEnd m (b i)) :=
        Measure.map_congr (hSeam.mono fun _ h => h i)
      _ = U.map (fun b => b i) := by
        have hEndPath : Measurable (fun b : ℕ → BlockPair E m => fun n => blockPairEnd m (b n)) :=
          Measurable.of_eval fun n => (measurable_blockPairEnd m).comp (measurable_pi_apply n)
        rw [← hU]
        exact (Measure.map_map (measurable_pi_apply i) hEndPath).symm
      _ = (L ^ i) ∘ₘ (L ∘ₘ μ) := trajMeasure_map_at _ L i
      _ = (L ^ (i + 1)) ∘ₘ μ := by rw [Kernel.pow_add, pow_one, Measure.comp_assoc]

private theorem pairBlockPathLaw_ae_equal [StandardBorelSpace E]
    (m : ℕ) (M : Kernel (E × E) (BlockPair E m)) [IsMarkovKernel M]
    (μ : Measure (E × E)) [IsProbabilityMeasure μ]
    (hStart : ∀ z, ∀ᵐ b ∂M z, blockPairStart m b = z)
    (hSame : ∀ z : E × E, z.1 = z.2 → ∀ᵐ b ∂M z, b.1 = b.2) :
    ∀ᵐ b ∂pairBlockPathLaw m M μ, ∀ i : ℕ,
      (blockPairStart m (b i)).1 = (blockPairStart m (b i)).2 → (b i).1 = (b i).2 := by
  let p := fun b : BlockPair E m =>
    (blockPairStart m b).1 = (blockPairStart m b).2 → b.1 = b.2
  have hp : MeasurableSet {b | p b} :=
    measurableSet_imp (measurableSet_eq_fun (measurable_fst.comp (measurable_blockPairStart m))
      (measurable_snd.comp (measurable_blockPairStart m)))
      (measurableSet_eq_fun measurable_fst measurable_snd)
  have hRow : ∀ z, ∀ᵐ b ∂M z, p b := by
    intro z
    by_cases hz : z.1 = z.2
    · exact (hSame z hz).mono fun _ hb _ => hb
    · filter_upwards [hStart z] with b hb he
      exact (hz (hb ▸ he)).elim
  refine ae_all_iff.mpr fun n => ?_
  have hAt : ∀ᵐ b ∂(pairBlockPathLaw m M μ).map (fun x => x n), p b := by
    rw [pairBlockPathLaw, trajMeasure_map_at]
    cases n with
    | zero =>
      rw [pow_zero, show (1 : Kernel (BlockPair E m) (BlockPair E m)) = Kernel.id from rfl,
        Measure.id_comp]
      exact ae_kernel_measure μ M hp hRow
    | succ n =>
      rw [Nat.add_comm n 1, Kernel.pow_add, pow_one, ← Measure.comp_assoc]
      exact ae_kernel_measure _ _ hp fun b => hRow (blockPairEnd m b)
  exact ae_of_ae_map (measurable_pi_apply n).aemeasurable hAt

set_option maxHeartbeats 900000 in
-- The final map comparisons elaborate several compositions of finite and infinite path laws.
/-- Construction of the actual paired trajectories, their literal original
marginals and the measurable coupling time with the stipulated geometric bound. -/
private theorem finite_step_path_coupling : FiniteStepPathCouplingTarget := by
  intro E _ _ ν K _ _ _ m hm ε hε hε₁ hMinor μ₀ _
  let _ : Nonempty E := nonempty_of_isProbabilityMeasure ν
  let _ : IsMarkovKernel (K ^ m) := blockEndpoint_isMarkov K m
  obtain ⟨_, L, _, hL, hSync, _, hFst, hSnd, hBound⟩ :=
    exists_endpoint_coupling ν (K ^ m) ε hε hε₁ hMinor
  let _ : IsMarkovKernel L := hL
  let M := pairedBlock K m L
  let μ := μ₀.prod ν
  let U := pairBlockPathLaw m M μ
  let Q := U.map (stitchPair m hm)
  let _ : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_stitchPair m hm).aemeasurable).mpr inferInstance
  have hStart (z : E × E) : ∀ᵐ b ∂M z, blockPairStart m b = z :=
    pairedBlock_ae_start K m L z (hFst z) (hSnd z) (hSync z)
  have hEnd (z : E × E) : (M z).map (blockPairEnd m) = L z :=
    pairedBlock_map_end K m L z (hFst z) (hSnd z) (hSync z)
  refine ⟨Q, inferInstance, ?_, ?_, ?_⟩
  · dsimp only [Q]
    rw [Measure.map_map measurable_fst (measurable_stitchPair m hm)]
    exact pairBlockPathLaw_stitch_marginal K m hm M μ μ₀ Prod.fst Prod.fst
      measurable_fst measurable_fst
      (by simp [μ]) (fun _ => rfl) (fun z => pairedBlock_map_fst K m L z (hFst z))
  · dsimp only [Q]
    rw [Measure.map_map measurable_snd (measurable_stitchPair m hm)]
    exact pairBlockPathLaw_stitch_marginal K m hm M μ ν Prod.snd Prod.snd
      measurable_snd measurable_snd
      (by simp [μ]) (fun _ => rfl) (fun z => pairedBlock_map_snd K m L z (hSnd z) (hSync z))
  · apply exists_measurable_meeting_from_grid Q m ε hε
    · intro i
      let bad := {z : E × E | z.1 ≠ z.2}
      have hBad : MeasurableSet bad := (measurableSet_eq_fun measurable_fst measurable_snd).compl
      have hEvalBad : MeasurableSet {ω : (ℕ → E) × (ℕ → E) | ω.1 (m * i) ≠ ω.2 (m * i)} :=
        (measurableSet_eq_fun ((measurable_pi_apply _).comp measurable_fst)
          ((measurable_pi_apply _).comp measurable_snd)).compl
      have hGrid : stitchPair (E := E) m hm ⁻¹'
          {ω : (ℕ → E) × (ℕ → E) | ω.1 (m * i) ≠ ω.2 (m * i)} =
            (fun b => blockPairStart m (b i)) ⁻¹' bad := by
        ext b
        simp [stitchPair, blockPairStart, stitchPath_boundary, bad]
      have hLaw : U.map (fun b => blockPairStart m (b i)) = (L ^ i) ∘ₘ μ :=
        pairBlockPathLaw_boundaries m M L μ hStart hEnd i
      have hMeasureStart : Measurable (fun b : ℕ → BlockPair E m => blockPairStart m (b i)) :=
        (measurable_blockPairStart m).comp (measurable_pi_apply i)
      dsimp only [Q]
      rw [measureReal_def, Measure.map_apply (measurable_stitchPair m hm) hEvalBad, hGrid,
        ← Measure.map_apply hMeasureStart hBad, hLaw]
      exact endpoint_mismatch_geometric_real L ε hε₁.le hBound μ i
    · have hSeam := blockTrajectory_ae_seams m M (M ∘ₘ μ) hStart
      have hSame := pairBlockPathLaw_ae_equal m M μ hStart (pairedBlock_ae_equal K m L)
      have hPred : MeasurableSet {ω : (ℕ → E) × (ℕ → E) | ∀ i n : ℕ,
          m * i ≤ n → ω.1 (m * i) = ω.2 (m * i) → ω.1 n = ω.2 n} := by
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun i => ?_
        rw [Set.ofPred_forall]
        refine MeasurableSet.iInter fun n => ?_
        by_cases hin : m * i ≤ n
        · simp only [hin, true_implies]
          exact measurableSet_imp
            (measurableSet_eq_fun ((measurable_pi_apply (m * i)).comp measurable_fst)
              ((measurable_pi_apply (m * i)).comp measurable_snd))
            (measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst)
              ((measurable_pi_apply n).comp measurable_snd))
        · simp [hin]
      apply (ae_map_iff (measurable_stitchPair m hm).aemeasurable hPred).mpr
      filter_upwards [hSeam, hSame] with b hb hs
      intro i n hin he
      change stitchPath m hm (fun j => (b j).1) (m * i) =
        stitchPath m hm (fun j => (b j).2) (m * i) at he
      rw [stitchPath_boundary, stitchPath_boundary] at he
      have hBlock (j : ℕ) (hij : i ≤ j) : (b j).1 = (b j).2 := by
        induction j, hij using Nat.le_induction with
        | base => exact hs i he
        | succ j _ ih =>
          apply hs (j + 1)
          rw [hb j]
          exact congrArg (blockEnd m) ih
      have hi : i ≤ n / m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using hin)
      exact congrArg
        (fun w : Block E m => w ⟨n % m, Finset.mem_Iic.2 (Nat.le_of_lt (Nat.mod_lt n hm))⟩)
        (hBlock (n / m) hi)

end FullCoupling

end WP.Probability.DoeblinPathCouplingProposal

namespace WP.Probability.SpineClassical

/-- The finite-step Doeblin coupling for the actual whole-path laws. -/
theorem classical_finite_step_path_coupling :
    DoeblinPathCouplingProposal.FiniteStepPathCouplingTarget :=
  DoeblinPathCouplingProposal.finite_step_path_coupling

end WP.Probability.SpineClassical
