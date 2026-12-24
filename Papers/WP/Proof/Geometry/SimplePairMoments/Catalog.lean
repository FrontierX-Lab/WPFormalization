import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Waist

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.SimplePairs
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}

abbrev Curve (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :=
  {γ : H.Primitive g n X // γ∈shortSimpleFamily H X L}

/-- The literal finite ordered product, retaining equal and intersecting pairs. -/
abbrev Pair (X : G.Moduli g n (fun _ => 0)) (L : ℝ) := Curve H X L × Curve H X L

def tuple {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L) :
    Fin 2→H.Primitive g n X := ![p.1.val,p.2.val]

def lengths {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L) : Fin 2→ℝ :=
  fun i => H.length (tuple H p i)

lemma curve_simple {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (γ : Curve H X L) : H.simple γ.val :=
  (Finset.mem_filter.mp γ.property).2

lemma curve_length_le {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (γ : Curve H X L) : H.length γ.val≤L :=
  (H.mem_shortPrimitive X L γ.val).mp (Finset.mem_filter.mp γ.property).1

def pairSum {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (F : (Fin 2→ℝ)→M) : M := ∑p : Pair H X L,F (lengths H p)

def selectedSum {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (select : Pair H X L→Prop) (F : (Fin 2→ℝ)→M) : M :=
  ∑p : Pair H X L,if select p then F (lengths H p) else 0

lemma selectedSum_eq_subtype {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (select : Pair H X L→Prop) (F : (Fin 2→ℝ)→M) :
    selectedSum H X L select F=∑p : {p : Pair H X L // select p},F (lengths H p.val) := by
  unfold selectedSum
  rw [←Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

lemma curve_sum {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (f : ℝ→M) : (∑γ : Curve H X L,f (H.length γ.val))=simpleSum H X L f := by
  unfold simpleSum
  exact (Finset.sum_subtype (shortSimpleFamily H X L) (fun _ => Iff.rfl) (fun γ => f (H.length γ))).symm

/-- Exact square/product identity on the full actual ordered pair catalog. -/
theorem pairSum_product (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (f1 f2 : ℝ→ℝ) :
    pairSum H X L (fun x => f1 (x 0)*f2 (x 1))=simpleSum H X L f1*simpleSum H X L f2 := by
  unfold pairSum
  rw [Fintype.sum_prod_type]
  change (∑a : Curve H X L,∑b : Curve H X L,f1 (H.length a.val)*f2 (H.length b.val))=_
  rw [←Finset.sum_mul_sum,curve_sum,curve_sum]

variable (T : MulticurveTopology.{u,v,w,z} G H)

def Diagonal {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L) : Prop := p.1.val=p.2.val

def Disjoint {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L) : Prop :=
  p.1.val≠p.2.val ∧ T.disjoint p.1.val p.2.val ∧ T.disjoint p.2.val p.1.val

def Nondisjoint {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L) : Prop :=
  p.1.val≠p.2.val ∧ ¬(T.disjoint p.1.val p.2.val ∧ T.disjoint p.2.val p.1.val)

lemma tuple_injective_iff {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L) :
    Function.Injective (tuple H p) ↔ p.1.val≠p.2.val := by
  constructor
  · intro hi he
    have hh := hi (show tuple H p 0=tuple H p 1 from he)
    exact (by norm_num : (0 : Fin 2)≠1) hh
  · intro h i j he
    fin_cases i <;> fin_cases j <;> simp_all [tuple,Ne.symm h]

lemma tuple_disjoint_iff {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L) :
    (∀i j : Fin 2,i≠j → T.disjoint (tuple H p i) (tuple H p j)) ↔
      T.disjoint p.1.val p.2.val ∧ T.disjoint p.2.val p.1.val := by
  constructor
  · intro h
    exact ⟨h 0 1 (by decide),h 1 0 (by decide)⟩
  · rintro ⟨h01,h10⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [tuple]

/-- Exhaustive finite pair splitting: diagonal, distinct disjoint, and
remaining distinct pairs. No quantitative intersection bound is assumed. -/
theorem pairSum_eq_three {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (F : (Fin 2→ℝ)→M) :
    pairSum H X L F=selectedSum H X L (Diagonal H) F+
      selectedSum H X L (Disjoint H T) F+selectedSum H X L (Nondisjoint H T) F := by
  unfold pairSum selectedSum
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases he : p.1.val=p.2.val
  · simp [Diagonal,Disjoint,Nondisjoint,he]
  · by_cases hd : T.disjoint p.1.val p.2.val ∧ T.disjoint p.2.val p.1.val
    · simp [Diagonal,Disjoint,Nondisjoint,he,hd]
    · simp [Diagonal,Disjoint,Nondisjoint,he,hd]

end WP.V5.Stage1.SimplePairs
