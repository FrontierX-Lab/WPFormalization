import Papers.WP.Proof.Probability.V5SpineClassicalProposal.MarkovTargets

/-! The tail of a homogeneous Ionescu–Tulcea trajectory given its actual
finite history is the original chain started at the last state of that history. -/

noncomputable section
set_option maxHeartbeats 450000

open MeasureTheory ProbabilityTheory Finset Preorder
open scoped ENNReal

namespace WP.Probability.SpineClassical

open SpineClassicalProposal

variable {E : Type} [MeasurableSpace E]

private abbrev History (E : Type*) (n : ℕ) := Finset.Iic n → E

/-- Last state of the original finite history, including history zero. -/
def historyEndState (n : ℕ) (h : History E n) : E := h ⟨n, Finset.mem_Iic.2 le_rfl⟩

private theorem measurable_historyEndState (n : ℕ) : Measurable (historyEndState (E := E) n) :=
  measurable_pi_apply _

private def singletonHistory (x : E) : History E 0 := fun _ => x

private theorem measurable_singletonHistory : Measurable (singletonHistory (E := E)) :=
  Measurable.of_eval fun _ => measurable_id

private def cropHistory (a b : ℕ) (p : History E (a+b)) : History E b :=
  fun i => p ⟨a+i.val, Finset.mem_Iic.mpr (Nat.add_le_add_left (Finset.mem_Iic.mp i.property) a)⟩

private theorem measurable_cropHistory (a b : ℕ) : Measurable (cropHistory (E := E) a b) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private def appendHistory (n : ℕ) (w : History E n × E) : History E (n+1) :=
  IicProdIoc (X := fun _ => E) n (n+1) (w.1, (MeasurableEquiv.piSingleton (X := fun _ => E) n) w.2)

private theorem measurable_appendHistory (n : ℕ) : Measurable (appendHistory (E := E) n) :=
  measurable_IicProdIoc.comp
    (measurable_fst.prodMk ((MeasurableEquiv.piSingleton (X := fun _ => E) n).measurable.comp measurable_snd))

private theorem cropHistory_append (a b : ℕ) :
    cropHistory (E := E) a (b+1) ∘ appendHistory (a+b) =
      appendHistory b ∘ Prod.map (cropHistory a b) id := by
  funext w i
  classical
  by_cases hi : i.val ≤ b
  · have hai : a+i.val ≤ a+b := Nat.add_le_add_left hi a
    simp only [Function.comp_apply, cropHistory, appendHistory, IicProdIoc_def, hi, hai,
      dite_true, Prod.map_fst]
  · have hai : ¬ a+i.val ≤ a+b := by omega
    have hp : ∀ (n : ℕ) (j : Finset.Ioc n (n+1)) (x : E),
        MeasurableEquiv.piSingleton (X := fun _ : ℕ => E) n x j = x := by
      intro n j x
      cases Nat.mem_Ioc_succ' j
      rfl
    simp only [Function.comp_apply, cropHistory, appendHistory, IicProdIoc_def, hi, hai,
      dite_false, hp, Prod.map_snd, id_eq]

private theorem stationary_history_successor (K : Kernel E E) [IsMarkovKernel K]
    {a b : ℕ} (hab : a ≤ b) :
    Kernel.partialTraj (X := fun _ => E) (stationaryHistoryKernel K) a (b+1) =
      ((Kernel.id ×ₖ stationaryHistoryKernel K b) ∘ₖ
        Kernel.partialTraj (X := fun _ => E) (stationaryHistoryKernel K) a b).map (appendHistory b) := by
  let addCoordinate := MeasurableEquiv.piSingleton (X := fun _ => E) b
  let merge := IicProdIoc (X := fun _ => E) b (b+1)
  let hist := Kernel.partialTraj (X := fun _ => E) (stationaryHistoryKernel K) a b
  let step := (Kernel.id : Kernel (History E b) (History E b)) ×ₖ stationaryHistoryKernel K b
  have hProd : step.map (Prod.map id addCoordinate) =
      Kernel.id ×ₖ (stationaryHistoryKernel K b).map addCoordinate := by
    rw [← Kernel.map_prod_map Kernel.id (stationaryHistoryKernel K b)
      measurable_id addCoordinate.measurable, Kernel.map_id]
  rw [Kernel.partialTraj_succ_of_le hab]
  change ((Kernel.id ×ₖ (stationaryHistoryKernel K b).map addCoordinate) ∘ₖ hist).map merge =
    (step ∘ₖ hist).map (merge ∘ Prod.map id addCoordinate)
  rw [← hProd, ← Kernel.map_comp]
  exact (Kernel.map_comp_right (step ∘ₖ hist) (measurable_id.prodMap addCoordinate.measurable)
    (measurable_IicProdIoc (X := fun _ => E))).symm

private theorem cropHistory_step (K : Kernel E E) [IsMarkovKernel K] (a b : ℕ) :
    (Kernel.id ×ₖ stationaryHistoryKernel K (a+b)).map (Prod.map (cropHistory a b) id) =
      (Kernel.id ×ₖ stationaryHistoryKernel K b).comap (cropHistory a b)
        (measurable_cropHistory a b) := by
  rw [← Kernel.map_prod_eq _ _ (measurable_cropHistory a b),
    Kernel.comap_prod _ _ (measurable_cropHistory a b), Kernel.id_map, Kernel.id_comap]
  rfl

private theorem partialTraj_crop_to_initial (K : Kernel E E) [IsMarkovKernel K] (a b : ℕ) :
    (Kernel.partialTraj (X := fun _ => E) (stationaryHistoryKernel K) a (a+b)).map (cropHistory a b) =
      (Kernel.partialTraj (X := fun _ => E) (stationaryHistoryKernel K) 0 b).comap (singletonHistory ∘ historyEndState a)
        (measurable_singletonHistory.comp (measurable_historyEndState a)) := by
  induction b with
  | zero =>
    change (Kernel.partialTraj (X := fun _ => E) (stationaryHistoryKernel K) a a).map (cropHistory a 0) = _
    have hCrop : cropHistory (E := E) a 0 = singletonHistory ∘ historyEndState a := by
      funext p i
      have hi : i.val = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Iic.mp i.property)
      simp [cropHistory, singletonHistory, historyEndState, hi]
    rw [Kernel.partialTraj_self, Kernel.partialTraj_self, hCrop, Kernel.id_map, Kernel.id_comap]

  | succ b ih =>
    let κ := stationaryHistoryKernel K
    let start := singletonHistory ∘ historyEndState (E := E) a
    have hStart : Measurable start := measurable_singletonHistory.comp (measurable_historyEndState a)
    change (Kernel.partialTraj (X := fun _ => E) κ a (a+b+1)).map (cropHistory a (b+1)) =
      (Kernel.partialTraj (X := fun _ => E) κ 0 (b+1)).comap start hStart
    rw [stationary_history_successor K (show a ≤ a+b by omega), stationary_history_successor K (Nat.zero_le b)]
    rw [← Kernel.map_comp_right _ (measurable_appendHistory (E := E) (a+b))
      (measurable_cropHistory (E := E) a (b+1)), cropHistory_append (E := E) a b,
      Kernel.map_comp_right _ ((measurable_cropHistory (E := E) a b).prodMap measurable_id)
        (measurable_appendHistory (E := E) b)]
    rw [Kernel.map_comp, cropHistory_step, ← Kernel.comp_map _ _ (measurable_cropHistory a b), ih]
    rw [Kernel.comap_map_comm _ hStart (measurable_appendHistory (E := E) b)]
    rw [← Kernel.comp_deterministic_eq_comap, ← Kernel.comp_deterministic_eq_comap, Kernel.comp_assoc]

/-- Read the full trajectory from time (a) onward, including state (a). -/
def trajectoryTail (a : ℕ) (x : ℕ → E) (b : ℕ) : E := x (a+b)

theorem measurable_trajectoryTail (a : ℕ) : Measurable (trajectoryTail (E := E) a) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- The original initial-state Ionescu–Tulcea kernel, including its
deterministic state at time zero. -/
def homogeneousTrajectory (K : Kernel E E) [IsMarkovKernel K] : Kernel E (ℕ → E) :=
  (Kernel.traj (X := fun _ => E) (stationaryHistoryKernel K) 0).comap singletonHistory measurable_singletonHistory

instance homogeneousTrajectory_isMarkov (K : Kernel E E) [IsMarkovKernel K] :
    IsMarkovKernel (homogeneousTrajectory K) := by
  unfold homogeneousTrajectory
  infer_instance

/-- Finite initial histories determine a finite measure on the full trajectory. -/
theorem trajectory_measure_ext_by_prefix (μ ν : Measure (ℕ → E)) [IsFiniteMeasure μ]
    (h : ∀ n : ℕ, μ.map (Preorder.frestrictLe n) = ν.map (Preorder.frestrictLe n)) :
    μ = ν := by
  apply MeasureTheory.ext_of_generate_finite (measurableCylinders (fun _ : ℕ => E))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro C hC
    obtain ⟨s, A, hA, rfl⟩ := (mem_measurableCylinders C).mp hC
    let n := s.sup id
    let read (p : History E n) (i : s) :=
      p ⟨i.val, Finset.mem_Iic.mpr (Finset.le_sup (f := id) i.property)⟩
    have hRead : Measurable read := Measurable.of_eval fun _ => measurable_pi_apply _
    have hCylinder : cylinder (α := fun _ : ℕ => E) s A =
        (Preorder.frestrictLe n : (ℕ → E) → History E n) ⁻¹' (read ⁻¹' A) := by
      ext x
      change (fun i : s => x i.val) ∈ A ↔ read ((Preorder.frestrictLe n : (ℕ → E) → History E n) x) ∈ A
      rfl
    rw [hCylinder, ← Measure.map_apply (measurable_frestrictLe n) (hRead hA),
      ← Measure.map_apply (measurable_frestrictLe n) (hRead hA), h n]
  · have he := congrArg (fun m : Measure (History E 0) => m Set.univ) (h 0)
    simpa only [Measure.map_apply (measurable_frestrictLe 0) MeasurableSet.univ,
      Set.preimage_univ] using he

/-- Given any original history, its entire homogeneous tail has the same
future law as the actual chain started from the last state of that history. -/
theorem stationary_history_traj_tail (K : Kernel E E) [IsMarkovKernel K]
    (a : ℕ) (p : Finset.Iic a → E) :
    (Kernel.traj (X := fun _ => E) (stationaryHistoryKernel K) a p).map (trajectoryTail a) =
      homogeneousTrajectory K (p ⟨a, Finset.mem_Iic.2 le_rfl⟩) := by
  let κ := stationaryHistoryKernel K
  let p₀ := singletonHistory (historyEndState a p)
  let hTail := measurable_trajectoryTail (E := E) a
  let _ : IsProbabilityMeasure ((Kernel.traj (X := fun _ => E) κ a p).map (trajectoryTail a)) :=
    (Measure.isProbabilityMeasure_map_iff hTail.aemeasurable).mpr inferInstance
  apply trajectory_measure_ext_by_prefix
  intro b
  change ((Kernel.traj (X := fun _ => E) κ a p).map (trajectoryTail a)).map
    (Preorder.frestrictLe b) = (Kernel.traj (X := fun _ => E) κ 0 p₀).map (Preorder.frestrictLe b)
  rw [Measure.map_map (measurable_frestrictLe b) hTail, Kernel.traj_map_frestrictLe_apply]
  have hg : Preorder.frestrictLe b ∘ trajectoryTail a =
      (cropHistory a b : History E (a+b) → History E b) ∘ Preorder.frestrictLe (a+b) := rfl
  rw [hg, ← Measure.map_map (measurable_cropHistory a b) (measurable_frestrictLe (a+b)),
    Kernel.traj_map_frestrictLe_apply, ← Kernel.map_apply _ (measurable_cropHistory a b),
    partialTraj_crop_to_initial]
  rfl

private theorem partialTraj_map_historyEndState (K : Kernel E E) [IsMarkovKernel K]
    {a b : ℕ} (hab : a ≤ b) :
    (Kernel.partialTraj (X := fun _ => E) (stationaryHistoryKernel K) a b).map (historyEndState b) =
      (K^(b-a)).comap (historyEndState a) (measurable_historyEndState a) := by
  let κ := stationaryHistoryKernel K
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Kernel.partialTraj_self, Nat.sub_self, pow_zero,
      show (1 : Kernel E E) = Kernel.id from rfl, Kernel.id_map, Kernel.id_comap]
  | succ b hab ih =>
    have hLast := Kernel.map_partialTraj_succ_self (X := fun _ => E) (κ := κ) b
    change (Kernel.partialTraj (X := fun _ => E) κ b (b+1)).map (historyEndState (b+1)) =
      K.comap (historyEndState b) (measurable_historyEndState b) at hLast
    rw [Kernel.partialTraj_succ_eq_comp hab, Kernel.map_comp, hLast,
      ← Kernel.comp_map _ _ (measurable_historyEndState b), ih,
      show b+1-a = (b-a)+1 by omega, pow_succ']
    rw [← Kernel.comp_deterministic_eq_comap, ← Kernel.comp_deterministic_eq_comap, ← Kernel.comp_assoc]
    rfl

/-- The actual (m)-step transition kernel is the coordinate of the full
Ionescu–Tulcea trajectory conditional on a fixed original history. -/
theorem stationary_history_traj_state (K : Kernel E E) [IsMarkovKernel K]
    (a m : ℕ) (p : Finset.Iic a → E) :
    (Kernel.traj (X := fun _ => E) (stationaryHistoryKernel K) a p).map (fun x => x (a+m)) =
      (K^m) (p ⟨a, Finset.mem_Iic.2 le_rfl⟩) := by
  show (Kernel.traj (X := fun _ => E) (stationaryHistoryKernel K) a p).map
    (historyEndState (a+m) ∘ Preorder.frestrictLe (a+m)) = _
  rw [← Measure.map_map (measurable_historyEndState _) (measurable_frestrictLe _),
    Kernel.traj_map_frestrictLe_apply,
    ← Kernel.map_apply _ (measurable_historyEndState _),
    partialTraj_map_historyEndState K (show a ≤ a+m by omega),
    show a+m-a = m by omega]
  rfl

private theorem homogeneousTrajectory_eq_trajMeasure (K : Kernel E E) [IsMarkovKernel K]
    (ν : Measure E) :
    homogeneousTrajectory K ∘ₘ ν = Kernel.trajMeasure (X := fun _ => E) ν (stationaryHistoryKernel K) := by
  rw [homogeneousTrajectory, ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, Kernel.trajMeasure]
  rfl

/-- The whole actual chain, read from time (m), has the initial measure
given by the original (m)-step Markov transition. -/
theorem trajMeasure_map_trajectoryTail (K : Kernel E E) [IsMarkovKernel K]
    (ν : Measure E) (m : ℕ) :
    (Kernel.trajMeasure (X := fun _ => E) ν (stationaryHistoryKernel K)).map (trajectoryTail m) =
      Kernel.trajMeasure (X := fun _ => E) ((K^m : Kernel E E) ∘ₘ ν) (stationaryHistoryKernel K) := by
  let κ := stationaryHistoryKernel K
  let h₀ := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => E)).symm
  have hTail : (Kernel.traj (X := fun _ => E) κ m).map (trajectoryTail m) =
      (homogeneousTrajectory K).comap (historyEndState m) (measurable_historyEndState m) := by
    apply Kernel.ext
    intro p
    rw [Kernel.map_apply _ (measurable_trajectoryTail m)]
    exact stationary_history_traj_tail K m p
  rw [← homogeneousTrajectory_eq_trajMeasure K ((K^m : Kernel E E) ∘ₘ ν), Kernel.trajMeasure,
    Measure.map_comp _ _ (measurable_trajectoryTail m),
    ← Kernel.traj_comp_partialTraj (Nat.zero_le m), Kernel.map_comp, hTail,
    ← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map, Measure.map_comp _ _ (measurable_historyEndState m),
    show (Kernel.partialTraj (X := fun _ => E) κ 0 m).map (historyEndState m) =
      (K^m).comap (historyEndState 0) (measurable_historyEndState 0) by
        simpa only [Nat.sub_zero] using partialTraj_map_historyEndState K (Nat.zero_le m)]
  rw [← Kernel.comp_deterministic_eq_comap, ← Measure.comp_assoc, Measure.deterministic_comp_eq_map,
    Measure.map_map (measurable_historyEndState 0) h₀.measurable]
  change homogeneousTrajectory K ∘ₘ ((K^m : Kernel E E) ∘ₘ (ν.map id)) = _
  rw [Measure.map_id]

/-- Shift preservation for the original stationary Ionescu–Tulcea law,
independently of the deferred ergodicity proposition. -/
theorem stationary_trajMeasure_shift_preserving (K : Kernel E E) [IsMarkovKernel K]
    (ν : Measure E) (hK : K.Invariant ν) :
    MeasurePreserving (leftShift : (ℕ → E) → (ℕ → E))
      (Kernel.trajMeasure (X := fun _ => E) ν (stationaryHistoryKernel K))
      (Kernel.trajMeasure (X := fun _ => E) ν (stationaryHistoryKernel K)) := by
  have hShift : (leftShift : (ℕ → E) → (ℕ → E)) = trajectoryTail 1 := by
    funext x n
    simp [leftShift, trajectoryTail, Nat.add_comm]
  rw [hShift]
  refine ⟨measurable_trajectoryTail _, ?_⟩
  rw [trajMeasure_map_trajectoryTail, pow_one, hK.def]

/-- Conditional on the actual finite history, the full tail beginning at its
last state is given by the original homogeneous trajectory kernel. -/
theorem trajMeasure_map_history_tail (K : Kernel E E) [IsMarkovKernel K]
    (ν : Measure E) [IsProbabilityMeasure ν] (a : ℕ) :
    let P := Kernel.trajMeasure (X := fun _ => E) ν (stationaryHistoryKernel K)
    P.map (fun ω => (Preorder.frestrictLe a ω, trajectoryTail a ω)) =
      (P.map (Preorder.frestrictLe a)) ⊗ₘ
        ((homogeneousTrajectory K).comap (historyEndState a) (measurable_historyEndState a)) := by
  let κ := stationaryHistoryKernel K
  let P := Kernel.trajMeasure (X := fun _ => E) ν κ
  let joint (ω : ℕ → E) := (Preorder.frestrictLe a ω, ω)
  have hJoint : Measurable joint := (measurable_frestrictLe a).prodMk measurable_id
  have hKJoint : (Kernel.traj (X := fun _ => E) κ 0).map joint =
      (Kernel.id ×ₖ Kernel.traj (X := fun _ => E) κ a) ∘ₖ
        Kernel.partialTraj (X := fun _ => E) κ 0 a := by
    apply Kernel.ext
    intro p
    rw [Kernel.map_apply _ hJoint, Kernel.comp_apply, ← Measure.compProd_eq_comp_prod]
    exact (Kernel.partialTraj_compProd_traj (X := fun _ => E) (κ := κ) (Nat.zero_le a) p).symm
  have hWhole : P.map joint = (P.map (Preorder.frestrictLe a)) ⊗ₘ
      Kernel.traj (X := fun _ => E) κ a := by
    change (Kernel.trajMeasure (X := fun _ => E) ν κ).map joint =
      ((Kernel.trajMeasure (X := fun _ => E) ν κ).map (Preorder.frestrictLe a)) ⊗ₘ _
    rw [Kernel.trajMeasure, Measure.map_comp _ _ hJoint, hKJoint,
      Measure.map_comp _ _ (measurable_frestrictLe a), Kernel.traj_map_frestrictLe,
      ← Measure.comp_assoc, Measure.compProd_eq_comp_prod]
  have hTail : (Kernel.traj (X := fun _ => E) κ a).map (trajectoryTail a) =
      (homogeneousTrajectory K).comap (historyEndState a) (measurable_historyEndState a) := by
    apply Kernel.ext
    intro p
    rw [Kernel.map_apply _ (measurable_trajectoryTail a)]
    exact stationary_history_traj_tail K a p
  change P.map (Prod.map id (trajectoryTail a) ∘ joint) = _
  rw [← Measure.map_map (measurable_id.prodMap (measurable_trajectoryTail a)) hJoint,
    hWhole, ← Measure.compProd_map (measurable_trajectoryTail a), hTail]

end WP.Probability.SpineClassical
