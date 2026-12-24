import Papers.WP.Proof.RandomGeometry.V5BCNative.FirstCut.CutPair
import Papers.WP.Proof.RandomGeometry.V5BCNative.CommonFollowup.FullPrefixLaw

/-! Exact two-step cut detection from a full finite window. The cemetery is
retained, and a detection at edge i requires i+2≤h, not i+1≤h. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace WP.V5.Brownian.BC.FirstCut
open Common Common.Followup WP.V5.Brownian.BC.Geometry VertexRoot

def prefixCut (h : ℕ) (p : PrefixData h) (i : Fin (h-1)) : Prop :=
  continuationType (p ⟨i.val,by omega⟩)≤Real.pi/2 ∧
    Real.pi/2≤finiteType (p ⟨i.val+1,by omega⟩)+continuationType (p ⟨i.val+1,by omega⟩)

def prefixCutObserved (h : ℕ) : FullPrefixCarrier h → Fin (h-1) → Prop
  | .inl _, _ => False
  | .inr p, i => prefixCut h p i

def noWindowCut (h : ℕ) (q : FullPrefixCarrier h) : Prop :=
  ∀ i : Fin (h-1), ¬prefixCutObserved h q i

theorem measurableSet_prefixCut (h : ℕ) (i : Fin (h-1)) :
    MeasurableSet {p | prefixCut h p i} := by
  have hs (j : Fin h) : Measurable (fun p : PrefixData h => p j) := measurable_pi_apply j
  exact (measurableSet_le
    (measurable_snd.fst.snd.comp (hs ⟨i.val,by omega⟩)) measurable_const).inter
    (measurableSet_le measurable_const
      ((measurable_snd.fst.fst.comp (hs ⟨i.val+1,by omega⟩)).add
        (measurable_snd.fst.snd.comp (hs ⟨i.val+1,by omega⟩))))

theorem measurableSet_prefixCutObserved (h : ℕ) (i : Fin (h-1)) :
    MeasurableSet {q | prefixCutObserved h q i} := by
  apply measurableSet_sum_iff.mpr
  exact ⟨MeasurableSet.empty, measurableSet_prefixCut h i⟩

theorem measurableSet_noWindowCut (h : ℕ) :
    MeasurableSet {q | noWindowCut h q} := by
  have he : {q | noWindowCut h q} = ⋂ i : Fin (h-1), {q | prefixCutObserved h q i}ᶜ := by
    ext q
    simp only [mem_iInter,mem_compl_iff,mem_ofPred_eq,noWindowCut]
  rw [he]
  exact MeasurableSet.iInter fun i => (measurableSet_prefixCutObserved h i).compl

theorem prefixCut_infinite (h : ℕ) (w : Spine 0) (i : Fin (h-1)) :
    prefixCut h (takePrefix h w.val) i ↔
      WP.V5.Brownian.SpineCut.angularCut zeroSpineType w i.val := Iff.rfl

theorem observedCut_literal (h : ℕ) (w : Spine 0) (i : Fin (h-1)) :
    prefixCutObserved h (.inr (takePrefix h w.val)) i ↔
      CutPair (.inr w) (spineVertex w i.val) (continuationPort (w.val i.val))
        (spineVertex w (i.val+1)) 0 :=
  (prefixCut_infinite h w i).trans (spineCutPair_iff w i.val).symm

theorem firstLiteralSpineCut_ge_iff (w : Spine 0) (m : ℕ) :
    (m : ℕ∞)≤firstLiteralSpineCut w ↔
      ∀ i : ℕ, i < m → ¬ CutPair (.inr w) (spineVertex w i) (continuationPort (w.val i))
        (spineVertex w (i+1)) 0 := by
  classical
  unfold firstLiteralSpineCut
  rw [le_iInf_iff]
  constructor
  · intro h i hi hc
    have he : (m : ℕ∞)≤(i : ℕ∞) := (h i).trans_eq (ite_eq_left hc)
    have : m ≤ i := by exact_mod_cast he
    omega
  · intro h i
    split_ifs with hc
    · have hi : m ≤ i := Nat.le_of_not_gt (fun hi => h i hi hc)
      exact_mod_cast hi
    · exact le_top

theorem noWindowCut_infinite_iff (h : ℕ) (w : Spine 0) :
    noWindowCut h (.inr (takePrefix h w.val)) ↔
      ((h-1 : ℕ) : ℕ∞)≤firstLiteralSpineCut w := by
  rw [firstLiteralSpineCut_ge_iff]
  constructor
  · intro hn i hi
    exact (not_congr (observedCut_literal h w ⟨i,hi⟩)).mp (hn ⟨i,hi⟩)
  · intro hn i
    exact (not_congr (observedCut_literal h w i)).mpr (hn i.val i.isLt)

/-- The finite-window tail is under the SAME actually existing source.
Depth2n+1 sees every possible cut edge0,...,2n−1 and both of its halves. -/
theorem actual_noWindowCut_tail : ∃ q : ℝ, 0≤q ∧ q<1 ∧
    ∀ S : ClassicalSpineSource zeroSpineType, ∀ n : ℕ,
      S.probability {w | noWindowCut (2*n+1) (.inr (takePrefix (2*n+1) w.val))} ≤
        ENNReal.ofReal (q^n) := by
  obtain ⟨q,hq,hq1,h⟩ := actual_literal_cut_geometric_tail
  refine ⟨q,hq,hq1,?_⟩
  intro S n
  apply (le_of_eq ?_).trans (h S n)
  apply congrArg S.probability
  ext w
  change noWindowCut (2*n+1) (.inr (takePrefix (2*n+1) w.val)) ↔
    (2*n : ℕ∞)≤firstLiteralSpineCut w
  rw [noWindowCut_infinite_iff]
  norm_num

end WP.V5.Brownian.BC.FirstCut
