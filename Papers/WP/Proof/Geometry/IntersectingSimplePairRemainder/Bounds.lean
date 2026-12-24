import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.Neighbors
import Papers.WP.Proof.Geometry.SimplePairMoments.Waist
import Papers.WP.Proof.Local.Joint.SourceBundle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped Classical BigOperators Topology
universe u v w z
namespace WP.V5.Stage1.IntersectingPairs
open Set Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.V5.Local.Joint
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)

/-- The original COMPLETE distinct nondisjoint actual ordered-pair statistic. -/
def weightedSum {M : Type*} [AddCommMonoid M] {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (F : (Fin 2→ℝ)→M) : M :=
  selectedSum H X L (Nondisjoint H T) F

include AC in
lemma nondisjoint_trace {g n : ℕ} {X : G.Moduli g n (fun _ => 0)} {L : ℝ}
    (p : Pair H X L) (hp : Nondisjoint H T p) :
    ¬Disjoint ((A.model g n X).curves.trace (A.primitiveEquiv g n X p.1.val))
      ((A.model g n X).curves.trace (A.primitiveEquiv g n X p.2.val)) := by
  intro hd
  apply hp.2
  exact ⟨(AC.disjoint_iff g n X _ _ hp.1).mpr hd,
    (AC.disjoint_iff g n X _ _ hp.1.symm).mpr hd.symm⟩

include AC in
/-- Every original short simple gamma has uniformly bounded actual
nondisjoint neighbours, using the original curve/trace identification. -/
theorem uniform_actual_neighbours (L : ℝ) (hL : 0≤L) :
    ∃K : ℕ,∀g n (X : G.Moduli g n (fun _ => 0)),
      DeckRegularity (A.model g n X).surface → ∀γ : Curve H X L,
        Fintype.card {δ : Curve H X L // Nondisjoint H T (γ,δ)}≤K := by
  obtain ⟨K,hK⟩ := uniform_intersecting_neighbours.{u,w} L hL
  refine ⟨K,?_⟩
  intro g n X reg γ
  let C := (A.model g n X).curves
  let f : {δ : Curve H X L // Nondisjoint H T (γ,δ)}→
      Neighbor C (A.primitiveEquiv g n X γ.val) L := fun δ =>
    ⟨A.primitiveEquiv g n X δ.val.val,by rw [A.length_eq];exact curve_length_le H δ.val,
      nondisjoint_trace H T A AC (γ,δ.val) δ.property⟩
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply Subtype.ext
    apply (A.primitiveEquiv g n X).injective
    exact congrArg (fun q : Neighbor C (A.primitiveEquiv g n X γ.val) L => q.val) he
  calc
    _ = Nat.card {δ : Curve H X L // Nondisjoint H T (γ,δ)} := Nat.card_eq_fintype_card.symm
    _ ≤ Nat.card (Neighbor C (A.primitiveEquiv g n X γ.val) L) := Nat.card_le_card_of_injective f hf
    _ ≤ K := hK _ C (AC.complete_domain g n X) reg _ (by rw [A.length_eq];exact curve_length_le H γ)

lemma pair_card_of_rows {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (K : ℕ)
    (hrows : ∀γ : Curve H X L,Fintype.card {δ : Curve H X L // Nondisjoint H T (γ,δ)}≤K) :
    Fintype.card {p : Pair H X L // Nondisjoint H T p}≤Fintype.card (Curve H X L)*K := by
  let e : {p : Pair H X L // Nondisjoint H T p}≃
      Σγ : Curve H X L,{δ : Curve H X L // Nondisjoint H T (γ,δ)} :=
    {toFun := fun p => ⟨p.val.1,⟨p.val.2,p.property⟩⟩
     invFun := fun q => ⟨(q.1,q.2.val),q.2.property⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}
  rw [Fintype.card_congr e,Fintype.card_sigma]
  exact (Finset.sum_le_sum (fun γ _ => hrows γ)).trans_eq (by simp)

lemma simpleSum_one_card {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    simpleSum H X L (fun _ => (1 : ℝ))=(Fintype.card (Curve H X L) : ℝ) := by
  rw [←curve_sum H]
  simp

include AC in
/-- A true all-n, all-genus POINTWISE estimate. Its only geometric
conditions are the existing SAME source/trace and ordinary deck regularity.
No neighbour-count or desired second-moment field is an input. -/
theorem uniform_pointwise_bound (L : ℝ) (hL : 0≤L) :
    ∃K : ℕ,∀g n (X : G.Moduli g n (fun _ => 0)),
      DeckRegularity (A.model g n X).surface →
      ∀F : (Fin 2→ℝ)→ℝ,∀C : ℝ,
      (∀R∈Icc (0 : Fin 2→ℝ) (fun _ => L),|F R|≤C) →
        |weightedSum H T X L F|≤((K : ℝ)*C)*simpleSum H X L (fun _ => 1) := by
  obtain ⟨K,hK⟩ := uniform_actual_neighbours H T A AC L hL
  refine ⟨K,?_⟩
  intro g n X reg F C hbound
  have hC : 0≤C := (abs_nonneg (F 0)).trans (hbound 0 ⟨le_rfl,fun _ => hL⟩)
  have hcard := pair_card_of_rows H T X L K (hK g n X reg)
  rw [weightedSum,selectedSum_eq_subtype]
  calc
    _ ≤ ∑p : {p : Pair H X L // Nondisjoint H T p},|F (lengths H p.val)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑_p : {p : Pair H X L // Nondisjoint H T p},C := by
      apply Finset.sum_le_sum
      intro p _
      apply hbound
      constructor <;> intro i
      · exact (H.length_pos _).le
      · fin_cases i
        · exact curve_length_le H p.val.1
        · exact curve_length_le H p.val.2
    _ = (Fintype.card {p : Pair H X L // Nondisjoint H T p} : ℝ)*C := by simp
    _ ≤ ((Fintype.card (Curve H X L) : ℝ)*(K : ℝ))*C :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hC
    _ = _ := by rw [simpleSum_one_card H];ring

end WP.V5.Stage1.IntersectingPairs
