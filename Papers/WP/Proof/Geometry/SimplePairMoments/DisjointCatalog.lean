import Papers.WP.Proof.Geometry.SimplePairMoments.Catalog

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SimplePairs
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

abbrev CutIndex (X : G.Moduli g n (fun _ => 0)) :=
  Σo : T.Orbit g n 2,{γ : Fin 2→H.Primitive g n X // T.orbitMem o X γ}

abbrev ShortIndex (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :=
  {j : CutIndex H T X // ∀i,H.length (j.2.val i)≤L}

/-- Actual cut tuples map to original finite ordered simple curves. -/
def shortToPair (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (j : ShortIndex H T X L) :
    {p : Pair H X L // Disjoint H T p} := by
  let γ := j.val.2.val
  have hshort (i : Fin 2) : γ i∈shortSimpleFamily H X L :=
    Finset.mem_filter.mpr ⟨(H.mem_shortPrimitive X L _).mpr (j.property i),
      T.orbit_simple j.val.1 X γ j.val.2.property i⟩
  let p : Pair H X L := (⟨γ 0,hshort 0⟩,⟨γ 1,hshort 1⟩)
  refine ⟨p,?_,?_,?_⟩
  · intro he
    have hi := T.orbit_injective j.val.1 X γ j.val.2.property he
    exact (by norm_num : (0 : Fin 2)≠1) hi
  · exact T.orbit_disjoint j.val.1 X γ j.val.2.property 0 1 (by decide)
  · exact T.orbit_disjoint j.val.1 X γ j.val.2.property 1 0 (by decide)

lemma shortToPair_tuple (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (j : ShortIndex H T X L) :
    tuple H (shortToPair H T X L j).val=j.val.2.val := by
  funext i
  fin_cases i <;> rfl

lemma shortToPair_bijective (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    Function.Bijective (shortToPair H T X L) := by
  constructor
  · rintro ⟨⟨o,γ⟩,hj⟩ ⟨⟨p,δ⟩,hk⟩ he
    have hγ : γ.val=δ.val := by
      have ht := congrArg (fun q => tuple H q.val) he
      rw [shortToPair_tuple,shortToPair_tuple] at ht
      exact ht
    have hop : o=p := orbitMem_unique T o p X γ.val γ.property (hγ ▸ δ.property)
    subst p
    apply Subtype.ext
    exact congrArg (Sigma.mk o) (Subtype.ext hγ)
  · intro p
    let γ := tuple H p.val
    have hinj : Function.Injective γ := (tuple_injective_iff H p.val).mpr p.property.1
    have hs : ∀i,H.simple (γ i) := by
      intro i
      fin_cases i
      · exact curve_simple H p.val.1
      · exact curve_simple H p.val.2
    have hd : ∀i j : Fin 2,i≠j → T.disjoint (γ i) (γ j) :=
      (tuple_disjoint_iff H T p.val).mpr p.property.2
    obtain ⟨o,ho,_hu⟩ := T.orbit_partition X γ hinj hs hd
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
    ShortIndex H T X L ≃ {p : Pair H X L // Disjoint H T p} :=
  Equiv.ofBijective (shortToPair H T X L) (shortToPair_bijective H T X L)

/-- Physical upper cutoffs in BOTH original ordered edge coordinates. -/
def pairLengthTest (L : ℝ) (F : (Fin 2→ℝ)→ℝ≥0∞) (x : Fin 2→ℝ) : ℝ≥0∞ :=
  if ∀i,x i≤L then F x else 0

lemma pairLengthTest_measurable (L : ℝ) (F : (Fin 2→ℝ)→ℝ≥0∞) (hF : Measurable F) :
    Measurable (pairLengthTest L F) := by
  have hm : MeasurableSet {x : Fin 2→ℝ | ∀i,x i≤L} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun i => measurableSet_le (measurable_pi_apply i) measurable_const)
  exact hF.ite hm measurable_const

/-- Complete actual disjoint-pair weighted dictionary at ALL physical
cutoffs. It uses orbit_partition directly, without a collar cutoff. -/
theorem disjointSum_eq_orbitSum (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (F : (Fin 2→ℝ)→ℝ≥0∞) :
    selectedSum H X L (Disjoint H T) F=
      ∑o : T.Orbit g n 2,T.orbitSum o (pairLengthTest L F) X := by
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
    _ = ∑'p : {p : Pair H X L // Disjoint H T p},F (lengths H p.val) :=
      (shortIndexEquiv H T X L).tsum_eq (fun p => F (lengths H p.val))
    _ = _ := by
      rw [tsum_fintype]
      exact (selectedSum_eq_subtype H X L (Disjoint H T) F).symm

variable (MI : MirzakhaniIntegration G H T)

include MI in
lemma disjointSum_measurable (L : ℝ) (F : (Fin 2→ℝ)→ℝ≥0∞) (hF : Measurable F) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => selectedSum H X L (Disjoint H T) F) := by
  simp_rw [disjointSum_eq_orbitSum H T]
  exact Finset.measurable_sum _ (fun o _ => MI.orbitSum_measurable o _ (pairLengthTest_measurable L F hF))

end WP.V5.Stage1.SimplePairs
