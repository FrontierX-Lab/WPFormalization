import Papers.WP.Proof.RandomGeometry.V5BCNative.Common.LegacyLikelihood

/-! Explicit conversion from the already-proved actual prefix-cell coproduct to
ordered spine steps. This is a coordinate conversion, not a geometric decoder. -/
noncomputable section
namespace WP.V5.Brownian.BC.Common
open MeasureTheory Set
open scoped ENNReal

/-- The complete siblings and both child types are retained. -/
def unpackPrefix : (c : WP.V5.BC.PrefixContext Unit) →
    WP.V5.BC.Coordinates (c.plug .nil) → PrefixData c.depth
  | .hole, _ => fun i => Fin.elim0 i
  | .left () s c, p =>
      let q := WP.V5.BC.splitBranch (c.plug .nil) s p
      Fin.cons (true, ((q.1.2, q.1.1), ⟨s, q.2.2⟩)) (unpackPrefix c q.2.1)
  | .right () s c, p =>
      let q := WP.V5.BC.splitBranch s (c.plug .nil) p
      Fin.cons (false, ((q.1.1, q.1.2), ⟨s, q.2.1⟩)) (unpackPrefix c q.2.2)

def legacyPrefixToData (h : ℕ) (p : WP.V5.BC.PrefixSpace h) : PrefixData h :=
  fun i => unpackPrefix p.1.val p.2 ⟨i.val, by rw [p.1.property]; exact i.isLt⟩

theorem measurable_unpackPrefix (c : WP.V5.BC.PrefixContext Unit) :
    Measurable (unpackPrefix c) := by
  induction c with
  | hole =>
    apply measurable_pi_iff.mpr
    intro i
    exact Fin.elim0 i
  | left u s c ih =>
    cases u
    have hq := (WP.V5.BC.splitBranch (c.plug .nil) s).measurable
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_const.prodMk ((hq.fst.snd.prodMk hq.fst.fst).prodMk
        ((WP.V5.BC.measurable_sigma_inclusion s).comp hq.snd.snd))
    · exact (measurable_pi_iff.mp ih j).comp hq.snd.fst
  | right u s c ih =>
    cases u
    have hq := (WP.V5.BC.splitBranch s (c.plug .nil)).measurable
    apply measurable_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_const.prodMk ((hq.fst.fst.prodMk hq.fst.snd).prodMk
        ((WP.V5.BC.measurable_sigma_inclusion s).comp hq.snd.fst))
    · exact (measurable_pi_iff.mp ih j).comp hq.snd.snd

theorem measurable_legacyPrefixToData (h : ℕ) : Measurable (legacyPrefixToData h) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro c
  apply measurable_pi_iff.mpr
  intro i
  exact measurable_pi_iff.mp (measurable_unpackPrefix c.val)
    ⟨i.val, by rw [c.property]; exact i.isLt⟩

def prefixMass : (h : ℕ) → PrefixData h → ℕ
  | 0, _ => 0
  | h + 1, p => stepMass (p 0) + prefixMass h (fun i => p i.succ)

def prefixTerminal : ℝ → (h : ℕ) → PrefixData h → ℝ
  | θ, 0, _ => θ
  | _, h + 1, p => prefixTerminal (continuationType (p 0)) h (fun i => p i.succ)

/-- Weak child-type cells used only as a.e.-equivalent measure coordinates.
The actual nondegenerate trajectory is the strict carrier of AngleSpine. -/
def PrefixAdmissible : ℝ → (h : ℕ) → PrefixData h → Prop
  | θ, 0, _ => 0 ≤ θ ∧ θ < Real.pi
  | θ, h + 1, p =>
    0 ≤ θ ∧ θ < Real.pi ∧
    θ < finiteType (p 0) + continuationType (p 0) ∧
    finiteType (p 0) + continuationType (p 0) < Real.pi ∧
    Admissible (finiteType (p 0)) (sideTree (p 0)).1 (sideTree (p 0)).2 ∧
    PrefixAdmissible (continuationType (p 0)) h (fun i => p i.succ)

theorem unpackPrefix_mass (c : WP.V5.BC.PrefixContext Unit)
    (p : WP.V5.BC.Coordinates (c.plug .nil)) :
    prefixMass c.depth (unpackPrefix c p) = c.sideLeaves := by
  induction c with
  | hole => rfl
  | left u s c ih =>
    cases u
    simp [unpackPrefix, prefixMass, stepMass, nonrootLeaves, sideTree, ih,
      WP.V5.BC.PrefixContext.sideLeaves, WP.V5.BC.PrefixContext.depth]
  | right u s c ih =>
    cases u
    simp [unpackPrefix, prefixMass, stepMass, nonrootLeaves, sideTree, ih,
      WP.V5.BC.PrefixContext.sideLeaves, WP.V5.BC.PrefixContext.depth]

theorem unpackPrefix_terminal (θ : ℝ) (c : WP.V5.BC.PrefixContext Unit)
    (p : WP.V5.BC.Coordinates (c.plug .nil)) :
    prefixTerminal θ c.depth (unpackPrefix c p) = WP.V5.BC.terminalType θ c p := by
  induction c generalizing θ with
  | hole => rfl
  | left u s c ih =>
    cases u
    simp [unpackPrefix, prefixTerminal, continuationType, ih,
      WP.V5.BC.terminalType, WP.V5.BC.PrefixContext.depth]
  | right u s c ih =>
    cases u
    simp [unpackPrefix, prefixTerminal, continuationType, ih,
      WP.V5.BC.terminalType, WP.V5.BC.PrefixContext.depth]

theorem unpackPrefix_admissible (θ : ℝ) (c : WP.V5.BC.PrefixContext Unit)
    (p : WP.V5.BC.Coordinates (c.plug .nil)) :
    PrefixAdmissible θ c.depth (unpackPrefix c p) ↔
      WP.V5.BC.Admissible θ (c.plug .nil) p := by
  induction c generalizing θ with
  | hole => rfl
  | left u s c ih =>
    cases u
    change WP.V5.BC.Coordinates (.node () (c.plug .nil) s) at p
    change _ ↔ WP.V5.BC.Admissible θ (.node () (c.plug .nil) s) p
    rw [WP.V5.BC.admissible_branch_iff]
    simp only [unpackPrefix, WP.V5.BC.PrefixContext.depth, PrefixAdmissible,
      Fin.cons_zero, Fin.cons_succ, finiteType, continuationType, sideTree]
    rw [ih, ← legacy_admissible]
    constructor
    · rintro ⟨h0, hπ, hs, hπs, ha, hb⟩
      exact ⟨h0, hπ, by simpa only [add_comm] using hs,
        by simpa only [add_comm] using hπs, hb, ha⟩
    · rintro ⟨h0, hπ, hs, hπs, ha, hb⟩
      exact ⟨h0, hπ, by simpa only [add_comm] using hs,
        by simpa only [add_comm] using hπs, hb, ha⟩
  | right u s c ih =>
    cases u
    change WP.V5.BC.Coordinates (.node () s (c.plug .nil)) at p
    change _ ↔ WP.V5.BC.Admissible θ (.node () s (c.plug .nil)) p
    rw [WP.V5.BC.admissible_branch_iff]
    simp only [unpackPrefix, WP.V5.BC.PrefixContext.depth, PrefixAdmissible,
      Fin.cons_zero, Fin.cons_succ, finiteType, continuationType, sideTree]
    rw [ih, ← legacy_admissible]
    rfl

theorem legacyPrefixToData_mass (h : ℕ) (p : WP.V5.BC.PrefixSpace h) :
    prefixMass h (legacyPrefixToData h p) = p.1.val.sideLeaves := by
  rcases p with ⟨⟨c, hc⟩, p⟩
  subst h
  exact unpackPrefix_mass c p

theorem legacyPrefixToData_terminal (θ : ℝ) (h : ℕ) (p : WP.V5.BC.PrefixSpace h) :
    prefixTerminal θ h (legacyPrefixToData h p) = WP.V5.BC.terminalType θ p.1.val p.2 := by
  rcases p with ⟨⟨c, hc⟩, p⟩
  subst h
  exact unpackPrefix_terminal θ c p

theorem legacyPrefixToData_admissible (θ : ℝ) (h : ℕ) (p : WP.V5.BC.PrefixSpace h) :
    PrefixAdmissible θ h (legacyPrefixToData h p) ↔
      WP.V5.BC.Admissible θ (p.1.val.plug .nil) p.2 := by
  rcases p with ⟨⟨c, hc⟩, p⟩
  subst h
  exact unpackPrefix_admissible θ c p

/-- The exact Y.3 expression on ordered actual prefix coordinates. ENNReal
retains genuine coefficients without requiring a separate finiteness lemma.
The admissibility guard specifies only a value off the measure's support. -/
def prefixRNDensity (θ : ℝ) (N h : ℕ) (p : PrefixData h) : ℝ≥0∞ := by
  classical
  exact if PrefixAdmissible θ h p ∧ prefixMass h p < N then
    (((N - prefixMass h p : ℕ) : ℝ≥0∞) / N) *
      (((ENNReal.ofReal xiCrit) ^ (N - prefixMass h p) *
        treeCoefficient (N - prefixMass h p) (prefixTerminal θ h p) /
          ENNReal.ofReal (H (prefixTerminal θ h p))) /
       ((ENNReal.ofReal xiCrit) ^ N * treeCoefficient N θ / ENNReal.ofReal (H θ)))
  else 0

theorem legacy_prefixRNDensity (θ : ℝ) (N h : ℕ) (p : WP.V5.BC.PrefixSpace h) :
    prefixRNDensity θ N h (legacyPrefixToData h p) =
      WP.V5.BC.prefixLikelihoodOnSpace θ N h p := by
  unfold prefixRNDensity
  rw [legacyPrefixToData_admissible, legacyPrefixToData_mass]
  simp only [legacyPrefixToData_terminal, WP.V5.BC.prefixLikelihoodOnSpace, WP.V5.BC.prefixLikelihood,
    legacy_xi, legacy_treeCoefficient, legacy_H]

end WP.V5.Brownian.BC.Common
