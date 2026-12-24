import Papers.WP.Proof.Geometry.OtherDisjointPairRemainder.Sum
import Papers.WP.Proof.Geometry.TwoPlanarCapLeading.Catalog
import Papers.WP.Proof.Geometry.SimplePairMoments.Waist

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.OtherDisjointPairs
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

/-- All actual ordered disjoint pairs outside the true two-planar-cap
star class. This includes bounding pairs, loop+bridge and every remaining
three-vertex path, with all actual cusp/genus assignments. -/
def Remaining {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L) : Prop :=
  ∃o : Orbit T g n,T.orbitMem o.val X (tuple H p)

lemma remaining_disjoint {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L)
    (h : Remaining H T p) : Disjoint H T p := by
  obtain ⟨o,ho⟩ := h
  exact ⟨(tuple_injective_iff H p).mp (T.orbit_injective o.val X _ ho),
    (tuple_disjoint_iff H T p).mp (T.orbit_disjoint o.val X _ ho)⟩

/-- The catalog is exactly the disjoint complement of the previously
proved two-cap leading class, on the SAME original curve tuple. -/
lemma remaining_iff_not_leading (hg : 1≤g) {X : G.Moduli g n (fun _ => 0)}
    {L : ℝ} (p : Pair H X L) :
    Remaining H T p ↔ Disjoint H T p ∧ ¬WP.V5.Stage1.TwoPlanarCaps.Leading H T p := by
  constructor
  · intro hp
    refine ⟨remaining_disjoint H T p hp,?_⟩
    rintro ⟨k,o,ho⟩
    obtain ⟨q,hq⟩ := hp
    have he := orbitMem_unique T q.val o.val X (tuple H p) hq ho
    apply q.property
    refine ⟨_,o.property.choose,?_⟩
    rw [he]
    exact o.property.choose_spec
  · rintro ⟨hd,hnot⟩
    have hinj := (tuple_injective_iff H p).mpr hd.1
    have hs : ∀i,H.simple (tuple H p i) := by
      intro i;fin_cases i
      · exact curve_simple H p.1
      · exact curve_simple H p.2
    have hdis := (tuple_disjoint_iff H T p).mpr hd.2
    obtain ⟨o,ho,_⟩ := T.orbit_partition X (tuple H p) hinj hs hdis
    have hn : Nonstar T o := by
      rintro ⟨k,f,hf⟩
      apply hnot
      apply (WP.V5.Stage1.TwoPlanarCaps.leading_iff_star H T hg p).mpr
      exact ⟨k,⟨o,f,hf⟩,ho⟩
    exact ⟨⟨o,hn⟩,ho⟩

def weightedSum {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (F : (Fin 2→ℝ)→M) : M := selectedSum H X L (Remaining H T) F

def count (X : G.Moduli g n (fun _ => 0)) (L : ℝ) : ℕ :=
  (Finset.univ.filter (Remaining H T : Pair H X L→Prop)).card

lemma count_NN (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    weightedSum H T X L (fun _ => (1 : ℝ≥0∞))=(count H T X L : ℝ≥0∞) := by
  unfold weightedSum selectedSum count
  rw [←Finset.sum_filter]
  simp

abbrev CutIndex (X : G.Moduli g n (fun _ => 0)) :=
  Σo : Orbit T g n,{γ : Fin 2→H.Primitive g n X // T.orbitMem o.val X γ}

abbrev ShortIndex (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :=
  {j : CutIndex H T X // ∀i,H.length (j.2.val i)≤L}

def shortToPair (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (j : ShortIndex H T X L) :
    {p : Pair H X L // Remaining H T p} := by
  let γ := j.val.2.val
  have hshort (i : Fin 2) : γ i∈WP.V5.Stage1.SimpleFirstMean.shortSimpleFamily H X L :=
    Finset.mem_filter.mpr ⟨(H.mem_shortPrimitive X L _).mpr (j.property i),
      T.orbit_simple j.val.1.val X γ j.val.2.property i⟩
  let p : Pair H X L := (⟨γ 0,hshort 0⟩,⟨γ 1,hshort 1⟩)
  refine ⟨p,j.val.1,?_⟩
  have he : tuple H p=γ := by funext i;fin_cases i <;> rfl
  rw [he]
  exact j.val.2.property

lemma shortToPair_tuple (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (j : ShortIndex H T X L) :
    tuple H (shortToPair H T X L j).val=j.val.2.val := by funext i;fin_cases i <;> rfl

lemma shortToPair_bijective (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    Function.Bijective (shortToPair H T X L) := by
  constructor
  · rintro ⟨⟨o,γ⟩,hj⟩ ⟨⟨p,δ⟩,hk⟩ he
    have hγ : γ.val=δ.val := by
      have ht := congrArg (fun q => tuple H q.val) he
      rw [shortToPair_tuple,shortToPair_tuple] at ht
      exact ht
    have hop : o=p := Subtype.ext (orbitMem_unique T o.val p.val X γ.val γ.property (hγ ▸ δ.property))
    subst p
    apply Subtype.ext
    exact congrArg (Sigma.mk o) (Subtype.ext hγ)
  · intro p
    obtain ⟨o,ho⟩ := p.property
    let γ := tuple H p.val
    have hl : ∀i,H.length (γ i)≤L := by
      intro i
      fin_cases i
      · exact curve_length_le H p.val.1
      · exact curve_length_le H p.val.2
    let j : ShortIndex H T X L := ⟨⟨o,⟨γ,ho⟩⟩,hl⟩
    refine ⟨j,?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> rfl

def shortIndexEquiv (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    ShortIndex H T X L ≃ {p : Pair H X L // Remaining H T p} :=
  Equiv.ofBijective (shortToPair H T X L) (shortToPair_bijective H T X L)

/-- Exact ALL-L actual remaining ordered-disjoint-pair dictionary. -/
theorem weightedSum_eq_orbitSum (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ≥0∞) :
    weightedSum H T X L F=∑o : Orbit T g n,T.orbitSum o.val (pairLengthTest L F) X := by
  let S : Set (CutIndex H T X) := {j | ∀i,H.length (j.2.val i)≤L}
  symm
  calc
    _ = ∑'j : CutIndex H T X,if ∀i,H.length (j.2.val i)≤L then F (fun i => H.length (j.2.val i)) else 0 := by
      symm
      rw [ENNReal.tsum_sigma',tsum_fintype]
      rfl
    _ = ∑'j : CutIndex H T X,S.indicator (fun j => F (fun i => H.length (j.2.val i))) j := by
      apply tsum_congr
      intro j
      by_cases hj : ∀i,H.length (j.2.val i)≤L
      · rw [ite_eq_left hj,Set.indicator_of_mem (show j∈S from hj)]
      · rw [ite_eq_right hj,Set.indicator_of_notMem (show j∉S from hj)]
    _ = ∑'j : S,F (fun i => H.length (j.val.2.val i)) :=
      (tsum_subtype S (fun j => F (fun i => H.length (j.2.val i)))).symm
    _ = ∑'j : ShortIndex H T X L,F (lengths H (shortToPair H T X L j).val) := by
      apply tsum_congr
      intro j
      unfold lengths
      rw [shortToPair_tuple]
    _ = ∑'p : {p : Pair H X L // Remaining H T p},F (lengths H p.val) :=
      (shortIndexEquiv H T X L).tsum_eq (fun p => F (lengths H p.val))
    _ = _ := by
      rw [tsum_fintype]
      exact (selectedSum_eq_subtype H X L (Remaining H T) F).symm

variable (MI : MirzakhaniIntegration G H T)
include MI in
lemma weightedSum_measurable (L : ℝ) (F : (Fin 2→ℝ)→ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => weightedSum H T X L F) := by
  simp_rw [weightedSum_eq_orbitSum H T]
  exact Finset.measurable_sum _ (fun o _ => MI.orbitSum_measurable o.val _ (pairLengthTest_measurable L F hF))

end WP.V5.Stage1.OtherDisjointPairs
