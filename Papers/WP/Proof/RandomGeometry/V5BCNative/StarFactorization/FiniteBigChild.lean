import Papers.WP.Proof.RandomGeometry.V5BCNative.StarFactorization.OrdinaryKernels

/-! The actual finite complete-decoration/cemetery algorithm. It scans the
fixed finite black-port list, retaining every OTHER child. On the total-size
event n its selected child, if present, is mathematically unique. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.StarFactor
open WP.V5.Brownian.BC.Geometry Common Common.Followup VertexRoot

abbrev CompleteWithCemetery := Unit ⊕ CompleteDecoration

def completeForPort (p : PatchShape) (I : BlackPort p)
    (d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p) : CompleteDecoration :=
  ⟨p,(d.1,⟨I,fun j => d.2 j.val⟩)⟩

open Classical in
def completeCodePorts (n : ℕ) (p : PatchShape) (ports : List (BlackPort p))
    (d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p) : CompleteWithCemetery :=
  ports.foldr (fun I acc => if n/2 < (d.2 I).1.numLeaves then
    Sum.inr (completeForPort p I d) else acc) (Sum.inl ())

open Classical in
def completeCode (n : ℕ) (d : FiniteForestSeed) : CompleteWithCemetery :=
  completeCodePorts n d.1 (Finset.univ : Finset (BlackPort d.1)).toList d.2

theorem measurable_completeForPort (p : PatchShape) (I : BlackPort p) :
    Measurable (completeForPort p I) := by
  have hdrop : Measurable (fun d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p =>
      (fun j : OtherPort p I => d.2 j.val)) := by
    apply measurable_pi_iff.mpr
    intro j
    exact (measurable_pi_apply j.val).comp measurable_snd
  have hI : Measurable (fun c : OtherChildren p I => (⟨I,c⟩ : Σ J : BlackPort p, OtherChildren p J)) :=
    WP.V5.BC.measurable_sigma_inclusion I
  exact (WP.V5.BC.measurable_sigma_inclusion p).comp
    (measurable_fst.prodMk (hI.comp hdrop))

theorem measurable_completeCodePorts (n : ℕ) (p : PatchShape) (ports : List (BlackPort p)) :
    Measurable (completeCodePorts n p ports) := by
  induction ports with
  | nil => exact measurable_const
  | cons I ports ih =>
    have hleaf : Measurable (fun d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p =>
        (d.2 I).1.numLeaves) :=
      measurable_nonrootLeaves.comp ((measurable_pi_apply I).comp measurable_snd)
    change Measurable (fun d => if n/2 < (d.2 I).1.numLeaves then
      Sum.inr (completeForPort p I d) else completeCodePorts n p ports d)
    exact Measurable.ite (measurableSet_lt measurable_const hleaf)
      (measurable_inr.comp (measurable_completeForPort p I)) ih

theorem measurable_completeCode (n : ℕ) : Measurable (completeCode n) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  classical
  change Measurable (completeCodePorts n p (Finset.univ : Finset (BlackPort p)).toList)
  exact measurable_completeCodePorts n p _

theorem bigChild_unique (n : ℕ) (d : FiniteForestSeed) (hsize : forestLeafCount d = n)
    (I J : BlackPort d.1) (hI : n/2 < (d.2.2 I).1.numLeaves)
    (hJ : n/2 < (d.2.2 J).1.numLeaves) : I = J := by
  classical
  by_contra hne
  have hp : (d.2.2 I).1.numLeaves + (d.2.2 J).1.numLeaves ≤
      ∑ j : BlackPort d.1, (d.2.2 j).1.numLeaves := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun j : BlackPort d.1 => (d.2.2 j).1.numLeaves)
      (Finset.subset_univ ({I,J} : Finset (BlackPort d.1))) (fun _ _ _ => Nat.zero_le _)
    simpa only [Finset.sum_pair hne] using h
  unfold forestLeafCount at hsize
  omega

theorem completeCodePorts_of_none (n : ℕ) (p : PatchShape) (ports : List (BlackPort p))
    (d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p)
    (h : ∀ I ∈ ports, ¬ n/2 < (d.2 I).1.numLeaves) :
    completeCodePorts n p ports d = Sum.inl () := by
  induction ports with
  | nil => rfl
  | cons I ports ih =>
    rw [completeCodePorts, List.foldr_cons, if_neg (h I (by simp))]
    exact ih (fun J hJ => h J (by simp [hJ]))

theorem completeCodePorts_of_unique (n : ℕ) (p : PatchShape) (ports : List (BlackPort p))
    (d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p)
    (I : BlackPort p) (hm : I ∈ ports) (hI : n/2 < (d.2 I).1.numLeaves)
    (hu : ∀ J ∈ ports, n/2 < (d.2 J).1.numLeaves → J = I) :
    completeCodePorts n p ports d = Sum.inr (completeForPort p I d) := by
  induction ports with
  | nil => simp at hm
  | cons J ports ih =>
    change (if n/2 < (d.2 J).1.numLeaves then Sum.inr (completeForPort p J d)
      else completeCodePorts n p ports d) = _
    by_cases hJ : n/2 < (d.2 J).1.numLeaves
    · rw [if_pos hJ, hu J (by simp) hJ]
    · rw [if_neg hJ]
      apply ih
      · rcases List.mem_cons.mp hm with he | hm
        · exact False.elim (hJ (he ▸ hI))
        · exact hm
      · exact fun L hL hlarge => hu L (by simp [hL]) hlarge

theorem completeCode_of_big (n : ℕ) (d : FiniteForestSeed) (hsize : forestLeafCount d = n)
    (I : BlackPort d.1) (hI : n/2 < (d.2.2 I).1.numLeaves) :
    completeCode n d = Sum.inr (completeForPort d.1 I d.2) := by
  apply completeCodePorts_of_unique n d.1 _ d.2 I (by simp) hI
  exact fun J _ hJ => bigChild_unique n d hsize J I hJ hI

def finiteCompleteLaw (n : ℕ) : Measure CompleteWithCemetery :=
  (finiteConditionedForestLaw n).map (completeCode n)

def rootCemeteryMass (n : ℕ) : ℝ≥0∞ :=
  finiteConditionedForestLaw n {d | completeCode n d = Sum.inl ()}

end WP.V5.Brownian.BC.StarFactor
