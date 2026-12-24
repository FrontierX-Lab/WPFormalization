import Papers.WP.Proof.RandomGeometry.V5BCNative.SpineCut.SourceEscape
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.Instances.ENat

/-! The literal half-angle obstruction on the same actual spine. Its edge
i is observed from steps i and i+1; the detection depth is edge index plus2.
This proves finite angular-cut detection, not a whole component/forest law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.SpineCut
open BC.Common TerminalDictionary

def angularCut (θ : SpineType) (w : Spine θ.val) (i : ℕ) : Prop :=
  continuationType (w.val i)≤Real.pi/2 ∧
    Real.pi/2≤finiteType (w.val (i+1))+continuationType (w.val (i+1))

lemma stepType_spine_val (θ : SpineType) (w : Spine θ.val) (i : ℕ) :
    (stepType (w.val i)).val=continuationType (w.val i) := by
  have hv:=w.property i
  have ht : continuationType (w.val i)∈Ico (0:ℝ) Real.pi :=
    ⟨hv.2.1.le,by linarith [hv.1,hv.2.2.2.1]⟩
  rw [stepType,validAngle_of_valid _ ht]

lemma goodPair_angularCut (θ : SpineType) (w : Spine θ.val) (i : ℕ)
    (hg : (w.val i,w.val (i+1))∈goodPair) : angularCut θ w i := by
  rcases hg with ⟨hlo,hhi⟩
  change (stepType (w.val i)).val≤Real.pi/2 at hlo
  change Real.pi/2≤(stepType (w.val (i+1))).val at hhi
  rw [stepType_spine_val] at hlo hhi
  exact ⟨hlo,by linarith [(w.property (i+1)).1]⟩

lemma measurableSet_angularCut (θ : SpineType) (i : ℕ) :
    MeasurableSet {w : Spine θ.val | angularCut θ w i} := by
  have hs (j : ℕ) : Measurable (fun w : Spine θ.val=>w.val j) :=
    (measurable_pi_apply j).comp measurable_subtype_coe
  exact (measurableSet_le (measurable_snd.fst.snd.comp (hs i)) measurable_const).inter
    (measurableSet_le measurable_const
      ((measurable_snd.fst.fst.comp (hs (i+1))).add (measurable_snd.fst.snd.comp (hs (i+1)))))

open _root_.Classical in
def firstAngularCut (θ : SpineType) (w : Spine θ.val) : ℕ∞ :=
  ⨅ i : ℕ,if angularCut θ w i then (i : ℕ∞) else ⊤

lemma measurable_firstAngularCut (θ : SpineType) : Measurable (firstAngularCut θ) := by
  let : BorelSpace ℕ∞ := ⟨borel_eq_top_of_countable.symm⟩
  unfold firstAngularCut
  apply Measurable.iInf
  intro i
  exact Measurable.ite (measurableSet_angularCut θ i) measurable_const measurable_const

lemma firstAngularCut_le (θ : SpineType) (w : Spine θ.val) (i : ℕ)
    (hc : angularCut θ w i) : firstAngularCut θ w≤(i:ℕ∞) := by
  classical
  exact (iInf_le _ i).trans_eq (ite_eq_left hc)

theorem actual_source_ae_finite_cut (θ : SpineType) (S : ClassicalSpineSource θ) :
    ∀ᵐ w ∂S.probability,firstAngularCut θ w<⊤ := by
  filter_upwards [actual_source_ae_cross θ S] with w hw
  obtain ⟨i,hi⟩:=hw
  exact lt_of_le_of_lt (firstAngularCut_le θ w (2*i) (goodPair_angularCut θ w (2*i) hi))
    (ENat.natCast_lt_top _)

/-- Uniform tail under the SAME full-side-tree source, all initial types
including0. No hitting-time distribution is an input. -/
theorem actual_cut_geometric_tail : ∃ q : ℝ,0≤q ∧ q<1 ∧
    ∀ θ : SpineType,∀ S : ClassicalSpineSource θ,∀ n : ℕ,
      S.probability {w | (2*n:ℕ∞)≤firstAngularCut θ w}≤ENNReal.ofReal (q^n) := by
  obtain ⟨q,hq,hq1,hbound⟩:=actual_source_avoidance_bound
  refine ⟨q,hq,hq1,?_⟩
  intro θ S n
  apply (measure_mono ?_).trans (hbound θ S n)
  intro w hw i hi hg
  have hcut:=goodPair_angularCut θ w (2*i.val) hg
  have ht: (2*n:ℕ∞)≤(2*i.val:ℕ∞):=hw.trans (firstAngularCut_le θ w (2*i.val) hcut)
  have hnat : 2*n≤2*i.val := by exact_mod_cast ht
  omega

theorem actual_source_exists_with_finite_cut (θ : SpineType) :
    ∃ S : ClassicalSpineSource θ,∀ᵐ w ∂S.probability,firstAngularCut θ w<⊤ := by
  obtain ⟨S⟩:=classical_spine_source_exists θ
  exact ⟨S,actual_source_ae_finite_cut θ S⟩

end WP.V5.Brownian.SpineCut
