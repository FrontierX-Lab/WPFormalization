import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.DisjointTuples
import Papers.WP.Proof.Geometry.SimplePairMoments.Catalog
import Papers.WP.Proof.Geometry.SimplePairMoments.DisjointCatalog

/-! The exact finite original pair dictionary for two prescribed cusp
types. Equal and intersecting pairs are retained explicitly. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped BigOperators ENNReal
universe u v w z
namespace WP.V5.DenseSimple
open WP.External WP.RandomGeometry WP.V5.Stage1.SimplePairs
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.PositivePlanar.Weighted
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) {g n : ℕ}

def TypedPair (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (k l : ℕ)
    (p : Pair H X L) : Prop :=
  p.1.val ∈ H.shortPlanar X k L ∧ p.2.val ∈ H.shortPlanar X l L

private theorem cap_simple_member (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (k : ℕ) (γ : H.Primitive g n X) (hγ : γ ∈ H.shortPlanar X k L) :
    γ ∈ shortSimpleFamily H X L := by
  classical
  obtain ⟨hlen,S,hS,_⟩ := (H.mem_shortPlanar X k L γ).mp hγ
  exact Finset.mem_filter.mpr ⟨(H.mem_shortPrimitive X L γ).mpr hlen,
    H.planar_simple γ S hS⟩

def typedPairEquiv (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (k l : ℕ) :
    ({γ // γ ∈ H.shortPlanar X k L} × {γ // γ ∈ H.shortPlanar X l L}) ≃
      {p : Pair H X L // TypedPair H X L k l p} where
  toFun p := ⟨(⟨p.1.val,cap_simple_member H X L k p.1.val p.1.property⟩,
    ⟨p.2.val,cap_simple_member H X L l p.2.val p.2.property⟩),p.1.property,p.2.property⟩
  invFun p := (⟨p.val.1.val,p.property.1⟩,⟨p.val.2.val,p.property.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem typed_product (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (k l : ℕ)
    (f : ℝ → ℝ≥0∞) :
    typeSum H X k L f * typeSum H X l L f =
      selectedSum H X L (TypedPair H X L k l) (fun x => f (x 0)*f (x 1)) := by
  classical
  rw [selectedSum_eq_subtype]
  have he := (typedPairEquiv H X L k l).sum_comp
    (fun p => f (lengths H p.val 0)*f (lengths H p.val 1))
  rw [←he,Fintype.sum_prod_type]
  change _ = ∑a : {γ // γ ∈ H.shortPlanar X k L},
    ∑b : {γ // γ ∈ H.shortPlanar X l L}, f (H.length a.val)*f (H.length b.val)
  rw [←Finset.sum_mul_sum]
  congr 1 <;> exact Finset.sum_subtype _ (fun _ => Iff.rfl) _

theorem typed_pair_partition (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (k l : ℕ)
    (F : (Fin 2 → ℝ) → ℝ≥0∞) :
    selectedSum H X L (TypedPair H X L k l) F =
      selectedSum H X L (fun p => TypedPair H X L k l p ∧ Diagonal H p) F +
      selectedSum H X L (fun p => TypedPair H X L k l p ∧ Disjoint H T p) F +
      selectedSum H X L (fun p => TypedPair H X L k l p ∧ Nondisjoint H T p) F := by
  classical
  unfold selectedSum
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases htype : TypedPair H X L k l p
  · by_cases he : p.1.val = p.2.val
    · simp [htype,Diagonal,WP.V5.Stage1.SimplePairs.Disjoint,Nondisjoint,he]
    · by_cases hd : T.disjoint p.1.val p.2.val ∧ T.disjoint p.2.val p.1.val
      · simp [htype,Diagonal,WP.V5.Stage1.SimplePairs.Disjoint,Nondisjoint,he,hd]
      · simp [htype,Diagonal,WP.V5.Stage1.SimplePairs.Disjoint,Nondisjoint,he,hd]
  · simp [htype]

def typedDisjointEquiv (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (k l : ℕ) :
    {p : Pair H X L // TypedPair H X L k l p ∧ Disjoint H T p} ≃
      DisjointPlanarTuple T X ![k,l] L where
  toFun p := ⟨⟨tuple H p.val,(tuple_injective_iff H p.val).mpr p.property.2.1,
    fun i => by
      fin_cases i
      · exact p.property.1.1
      · exact p.property.1.2⟩,
    (tuple_disjoint_iff H T p.val).mpr p.property.2.2⟩
  invFun γ := by
    let p : Pair H X L :=
      (⟨γ.val.val 0,cap_simple_member H X L k _ (γ.val.property.2 0)⟩,
       ⟨γ.val.val 1,cap_simple_member H X L l _ (γ.val.property.2 1)⟩)
    have ht : tuple H p = γ.val.val := by funext i;fin_cases i <;> rfl
    refine ⟨p,⟨γ.val.property.2 0,γ.val.property.2 1⟩,?_,?_⟩
    · exact (tuple_injective_iff H p).mp (ht.symm ▸ γ.val.property.1)
    · exact (tuple_disjoint_iff H T p).mp (ht.symm ▸ γ.property)
  left_inv p := by apply Subtype.ext;apply Prod.ext <;> exact Subtype.ext rfl
  right_inv γ := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl

theorem typed_disjoint_sum (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (k l : ℕ) (f : ℝ → ℝ≥0∞) :
    selectedSum H X L (fun p => TypedPair H X L k l p ∧ Disjoint H T p)
      (fun x => f (x 0)*f (x 1)) =
      generalPlanarStarWindowSum T g n 2 ![k,l]
        (pairLengthTest L (fun x => f (x 0)*f (x 1))) X +
      generalPlanarRemainderWindowSum T g n 2 ![k,l]
        (pairLengthTest L (fun x => f (x 0)*f (x 1))) X := by
  classical
  rw [selectedSum_eq_subtype]
  have he := (typedDisjointEquiv H T X L k l).sum_comp
    (fun γ => f (H.length (γ.val.val 0))*f (H.length (γ.val.val 1)))
  calc
    _ = ∑γ : DisjointPlanarTuple T X ![k,l] L,
        f (H.length (γ.val.val 0))*f (H.length (γ.val.val 1)) := by
      convert he using 1
      congr 1
      ext a
      simp
    _ = ∑'γ : DisjointPlanarTuple T X ![k,l] L,
        f (H.length (γ.val.val 0))*f (H.length (γ.val.val 1)) := (tsum_fintype _).symm
    _ = ∑'γ : DisjointPlanarTuple T X ![k,l] L,
        pairLengthTest L (fun x => f (x 0)*f (x 1))
          (fun i => H.length (γ.val.val i)) := by
      apply tsum_congr
      intro γ
      have hlens : ∀ i, H.length (γ.val.val i) ≤ L :=
        fun i => ((H.mem_shortPlanar X (![k,l] i) L _).mp (γ.val.property.2 i)).1
      simp only [pairLengthTest,ite_eq_left hlens]
    _ = _ := disjoint_star_remainder T hg X ![k,l] L _
      (fun _ hx => by simp only [pairLengthTest,ite_eq_right hx])

private theorem selected_mono (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (p q : Pair H X L → Prop) (hpq : ∀ a, p a → q a)
    (F : (Fin 2 → ℝ) → ℝ≥0∞) : selectedSum H X L p F ≤ selectedSum H X L q F := by
  classical
  apply Finset.sum_le_sum
  intro a _
  by_cases hp : p a
  · simp only [ite_eq_left hp,ite_eq_left (hpq a hp)]
    exact le_rfl
  · simp only [ite_eq_right hp]
    exact bot_le

/-- Original typed curve products are bounded by the EXACT ordered
star/remainder term and the complete original diagonal/intersection
terms. No factor depending on the ambient carrier pool is introduced. -/
theorem typed_product_upper (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (k l : ℕ) (f : ℝ → ℝ≥0∞) :
    typeSum H X k L f * typeSum H X l L f ≤
      selectedSum H X L (Diagonal H) (fun x => f (x 0)*f (x 1)) +
      (generalPlanarStarWindowSum T g n 2 ![k,l]
          (pairLengthTest L (fun x => f (x 0)*f (x 1))) X +
        generalPlanarRemainderWindowSum T g n 2 ![k,l]
          (pairLengthTest L (fun x => f (x 0)*f (x 1))) X) +
      selectedSum H X L (Nondisjoint H T) (fun x => f (x 0)*f (x 1)) := by
  rw [typed_product,typed_pair_partition,typed_disjoint_sum H T hg]
  exact add_le_add (add_le_add
    (selected_mono H X L _ _ (fun _ h => h.2) _) le_rfl)
      (selected_mono H X L _ _ (fun _ h => h.2) _)

end WP.V5.DenseSimple
