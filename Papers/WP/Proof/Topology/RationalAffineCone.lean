import Papers.WP.Proof.Topology.RationalAffineSimplexChains

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open WP.Topology.RationalSingularChains
open scoped Simplicial

namespace WP.Topology.RationalSubdivision

/-- Prepending a genuine point of the convex standard simplex. -/
def cone (m : ℕ) (b : delta m) (n : ℕ) :
    (affineChains m).X n ⟶ (affineChains m).X (n + 1) :=
  Sigma.desc (fun v => (vertexSet (delta m)).ιChainComplex (Fin.cons b v))

@[reassoc (attr := simp)] lemma iota_cone {m n : ℕ} (b : delta m) (v : affineVertices m n) :
    (vertexSet (delta m)).ιChainComplex v ≫ cone m b n =
      (vertexSet (delta m)).ιChainComplex (Fin.cons b v) := by
  simp [cone, SSet.ιChainComplex]

@[simp] lemma cone_generator {m n : ℕ} (b : delta m) (v : affineVertices m n) :
    cone m b n (affineGenerator v) = affineGenerator (Fin.cons b v) :=
  congrArg (fun f : coefficient ⟶ (affineChains m).X (n + 1) => f 1) (iota_cone b v)

@[simp] lemma face_cons_zero {V : Type} {n : ℕ} (b : V) (v : Fin (n + 1) → V) :
    (vertexSet V).δ 0 (Fin.cons b v) = v := rfl

@[simp] lemma face_cons_succ {V : Type} {n : ℕ} (b : V) (v : Fin (n + 2) → V)
    (i : Fin (n + 2)) :
    (vertexSet V).δ i.succ (Fin.cons b v) = Fin.cons b ((vertexSet V).δ i v) := by
  exact Fin.cons_comp_succ_succAbove b v i

/-- The positive-degree cone formula on the actual affine chain objects. -/
lemma cone_boundary_succ (m n : ℕ) (b : delta m) :
    cone m b (n + 1) ≫ (affineChains m).d (n + 2) (n + 1) =
      𝟙 _ - (affineChains m).d (n + 1) n ≫ cone m b n := by
  apply (vertexSet (delta m)).chainComplex_hom_ext
  intro v
  change affineVertices m (n + 1) at v
  simp only [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, iota_cone,
    SSet.ιChainComplex_d, Preadditive.sum_comp, Preadditive.zsmul_comp]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, face_cons_zero b v, Fin.val_succ,
    face_cons_succ b v, pow_succ, mul_neg_one, neg_smul]
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]

lemma cone_homotopy_positive (m n : ℕ) (b : delta m) :
    cone m b (n + 1) ≫ (affineChains m).d (n + 2) (n + 1) +
      (affineChains m).d (n + 1) n ≫ cone m b n = 𝟙 _ := by
  rw [cone_boundary_succ]
  abel

abbrev pointInclusion (m : ℕ) (b : delta m) : coefficient ⟶ (affineChains m).X 0 :=
  (vertexSet (delta m)).ιChainComplex (fun _ => b)

/-- Degree zero retains the augmentation correction; the original d₀₀ is still zero. -/
lemma cone_boundary_zero (m : ℕ) (b : delta m) :
    cone m b 0 ≫ (affineChains m).d 1 0 =
      𝟙 _ - augmentation m ≫ pointInclusion m b := by
  apply (vertexSet (delta m)).chainComplex_hom_ext
  intro v
  change affineVertices m 0 at v
  simp only [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, iota_cone,
    SSet.ιChainComplex_d]
  rw [Fin.sum_univ_two]
  have hf : (vertexSet (delta m)).δ 1 (Fin.cons b v) = (fun _ : Fin 1 => b) := by
    funext i
    fin_cases i
    rfl
  simp [face_cons_zero b v, hf, augmentation, pointInclusion, SSet.ιChainComplex, sub_eq_add_neg]

/-- Cone naturality holds even for noninjective vertex maps. -/
@[reassoc] lemma cone_natural {m k : ℕ} (f : delta m → delta k) (b : delta m) (n : ℕ) :
    cone m b n ≫ (affinePost f).f (n + 1) =
      (affinePost f).f n ≫ cone k (f b) n := by
  apply (vertexSet (delta m)).chainComplex_hom_ext
  intro v
  simp only [← Category.assoc, iota_cone, SSet.ι_chainComplexMap_f]
  congr 1
  exact Fin.comp_cons f b v

end WP.Topology.RationalSubdivision
