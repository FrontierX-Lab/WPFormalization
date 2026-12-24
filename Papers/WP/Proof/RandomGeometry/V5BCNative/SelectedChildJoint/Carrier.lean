import Papers.WP.Proof.RandomGeometry.V5BCNative.ConditionedChild.RootJoint

/-! Literal joint complete-decoration/selected-ACTUAL-child recording on the
same original finite forest. Exactly the old port scan and real cemetery
are retained; the omitted child is never independently replaced here. -/
noncomputable section
namespace WP.V5.Brownian.BC.SelectedChildJoint
open Common Common.Followup VertexRoot StarFactor MeasureTheory Set

abbrev JointCemetery := Unit ⊕ (CompleteDecoration × FiniteTree)

open Classical in
def jointCodePorts (n : ℕ) (p : PatchShape) (ports : List (BlackPort p))
    (d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p) : JointCemetery :=
  ports.foldr (fun I acc => if n/2 < (d.2 I).1.numLeaves then
    Sum.inr (completeForPort p I d,d.2 I) else acc) (Sum.inl ())

open Classical in
def jointCode (n : ℕ) (d : FiniteForestSeed) : JointCemetery :=
  jointCodePorts n d.1 (Finset.univ : Finset (BlackPort d.1)).toList d.2

theorem measurable_jointCodePorts (n : ℕ) (p : PatchShape) (ports : List (BlackPort p)) :
    Measurable (jointCodePorts n p ports) := by
  induction ports with
  | nil => exact measurable_const
  | cons I ports ih =>
    have hleaf : Measurable (fun d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p =>
        (d.2 I).1.numLeaves) :=
      measurable_nonrootLeaves.comp ((measurable_pi_apply I).comp measurable_snd)
    change Measurable (fun d => if n/2 < (d.2 I).1.numLeaves then
      Sum.inr (completeForPort p I d,d.2 I) else jointCodePorts n p ports d)
    exact Measurable.ite (measurableSet_lt measurable_const hleaf)
      (measurable_inr.comp ((measurable_completeForPort p I).prodMk
        ((measurable_pi_apply I).comp measurable_snd))) ih

theorem measurable_jointCode (n : ℕ) : Measurable (jointCode n) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  classical
  change Measurable (jointCodePorts n p (Finset.univ : Finset (BlackPort p)).toList)
  exact measurable_jointCodePorts n p _

theorem jointCodePorts_of_none (n : ℕ) (p : PatchShape) (ports : List (BlackPort p))
    (d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p)
    (h : ∀ I ∈ ports, ¬ n/2 < (d.2 I).1.numLeaves) :
    jointCodePorts n p ports d=Sum.inl () := by
  induction ports with
  | nil => rfl
  | cons I ports ih =>
    rw [jointCodePorts,List.foldr_cons,ite_eq_right (h I (by simp))]
    exact ih (fun J hJ => h J (by simp [hJ]))

theorem jointCodePorts_of_unique (n : ℕ) (p : PatchShape) (ports : List (BlackPort p))
    (d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p)
    (I : BlackPort p) (hm : I ∈ ports) (hI : n/2 < (d.2 I).1.numLeaves)
    (hu : ∀ J ∈ ports, n/2 < (d.2 J).1.numLeaves → J=I) :
    jointCodePorts n p ports d=Sum.inr (completeForPort p I d,d.2 I) := by
  induction ports with
  | nil => simp at hm
  | cons J ports ih =>
    change (if n/2 < (d.2 J).1.numLeaves then Sum.inr (completeForPort p J d,d.2 J)
      else jointCodePorts n p ports d)=_
    by_cases hJ : n/2 < (d.2 J).1.numLeaves
    · rw [ite_eq_left hJ,hu J (by simp) hJ]
    · rw [ite_eq_right hJ]
      apply ih
      · rcases List.mem_cons.mp hm with he | hm
        · exact False.elim (hJ (he ▸ hI))
        · exact hm
      · exact fun L hL hlarge => hu L (by simp [hL]) hlarge

theorem jointCode_of_big (n : ℕ) (d : FiniteForestSeed) (hs : forestLeafCount d=n)
    (I : BlackPort d.1) (hI : n/2 < (d.2.2 I).1.numLeaves) :
    jointCode n d=Sum.inr (completeForPort d.1 I d.2,d.2.2 I) := by
  classical
  apply jointCodePorts_of_unique n d.1 _ d.2 I (by simp) hI
  exact fun J _ hJ => bigChild_unique n d hs J I hJ hI

/-- Forget only the recorded actual selected child. This is the old scan,
for EVERY forest, independently of any total-size or probability premise. -/
theorem jointCode_forget (n : ℕ) (d : FiniteForestSeed) :
    Sum.map id Prod.fst (jointCode n d)=completeCode n d := by
  classical
  unfold jointCode completeCode
  generalize (Finset.univ : Finset (BlackPort d.1)).toList=ports
  induction ports with
  | nil => rfl
  | cons I ports ih =>
    change Sum.map id Prod.fst (if n/2 < (d.2.2 I).1.numLeaves then
      Sum.inr (completeForPort d.1 I d.2,d.2.2 I) else jointCodePorts n d.1 ports d.2)=
      (if n/2 < (d.2.2 I).1.numLeaves then Sum.inr (completeForPort d.1 I d.2)
        else completeCodePorts n d.1 ports d.2)
    split_ifs <;> simp_all

end WP.V5.Brownian.BC.SelectedChildJoint
