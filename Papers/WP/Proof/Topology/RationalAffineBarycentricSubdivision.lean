import Papers.WP.Proof.Topology.RationalAffineCone

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open WP.Topology.RationalSingularChains
open scoped Simplicial

namespace WP.Topology.RationalSubdivision

def center {m n : ℕ} (v : affineVertices m n) : delta m :=
  interpolate v StdSimplex.barycenter

@[simp] lemma center_zero {m : ℕ} (v : affineVertices m 0) : center v = v 0 := by
  simp [center, StdSimplex.barycenter_fin_one]

@[simp] lemma center_natural {m k n : ℕ}
    (f : ConvexSpace.AffineMap ℝ (delta m) (delta k)) (v : affineVertices m n) :
    center (f ∘ v) = f (center v) :=
  (interpolate_postcompose f v _).symm

def subdivision (m : ℕ) : (n : ℕ) → (affineChains m).X n ⟶ (affineChains m).X n :=
  Nat.rec (motive := fun n => (affineChains m).X n ⟶ (affineChains m).X n)
    (𝟙 _) (fun n previous => Sigma.desc (fun v =>
      (vertexSet (delta m)).ιChainComplex v ≫ (affineChains m).d (n + 1) n ≫
        previous ≫ cone m (center v) n))

@[simp] lemma subdivision_zero (m : ℕ) : subdivision m 0 = 𝟙 _ := rfl

@[reassoc (attr := simp)] lemma iota_subdivision_succ {m n : ℕ}
    (v : affineVertices m (n + 1)) :
    (vertexSet (delta m)).ιChainComplex v ≫ subdivision m (n + 1) =
      (vertexSet (delta m)).ιChainComplex v ≫ (affineChains m).d (n + 1) n ≫
        subdivision m n ≫ cone m (center v) n := by
  simp [subdivision, SSet.ιChainComplex]

private lemma cone_positive_cycle (m n : ℕ) (b : delta m) {W : ModuleCat ℚ}
    (c : W ⟶ (affineChains m).X (n + 1)) (hc : c ≫ (affineChains m).d (n + 1) n = 0) :
    c ≫ cone m b (n + 1) ≫ (affineChains m).d (n + 2) (n + 1) = c := by
  rw [cone_boundary_succ, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, hc, zero_comp, sub_zero]

private lemma cone_zero_cycle (m : ℕ) (b : delta m) {W : ModuleCat ℚ}
    (c : W ⟶ (affineChains m).X 0) (hc : c ≫ augmentation m = 0) :
    c ≫ cone m b 0 ≫ (affineChains m).d 1 0 = c := by
  rw [cone_boundary_zero, Preadditive.comp_sub, Category.comp_id,
    ← Category.assoc, hc, zero_comp, sub_zero]

lemma subdivision_boundary (m n : ℕ) :
    subdivision m (n + 1) ≫ (affineChains m).d (n + 1) n =
      (affineChains m).d (n + 1) n ≫ subdivision m n := by
  induction n with
  | zero =>
    apply (vertexSet (delta m)).chainComplex_hom_ext
    intro v
    change affineVertices m 1 at v
    rw [← Category.assoc, iota_subdivision_succ]
    have hc : ((vertexSet (delta m)).ιChainComplex v ≫ (affineChains m).d 1 0) ≫
        augmentation m = 0 := by rw [Category.assoc, augmentation_boundary, comp_zero]
    simpa only [subdivision_zero, Category.comp_id, Category.id_comp, Category.assoc] using
      cone_zero_cycle m (center v)
        ((vertexSet (delta m)).ιChainComplex v ≫ (affineChains m).d 1 0) hc
  | succ n ih =>
    apply (vertexSet (delta m)).chainComplex_hom_ext
    intro v
    change affineVertices m (n + 2) at v
    rw [← Category.assoc, iota_subdivision_succ]
    have hz : ((affineChains m).d (n + 2) (n + 1) ≫ subdivision m (n + 1)) ≫
        (affineChains m).d (n + 1) n = 0 := by
      rw [Category.assoc, ih, ← Category.assoc, HomologicalComplex.d_comp_d, zero_comp]
    have hc : ((vertexSet (delta m)).ιChainComplex v ≫
        (affineChains m).d (n + 2) (n + 1) ≫ subdivision m (n + 1)) ≫
        (affineChains m).d (n + 1) n = 0 := by
      simpa only [Category.assoc, comp_zero] using
        congrArg (fun k => (vertexSet (delta m)).ιChainComplex v ≫ k) hz
    simpa only [Category.assoc] using
      cone_positive_cycle m n (center v)
        ((vertexSet (delta m)).ιChainComplex v ≫
          (affineChains m).d (n + 2) (n + 1) ≫ subdivision m (n + 1)) hc

def subdivisionChain (m : ℕ) : affineChains m ⟶ affineChains m :=
  ChainComplex.ofHom (subdivision m) (subdivision_boundary m)

/-- Hatcher's unnormalised choice retains the constant degree-one simplex at degree zero. -/
def prism (m : ℕ) : (n : ℕ) → (affineChains m).X n ⟶ (affineChains m).X (n + 1) :=
  Nat.rec (motive := fun n => (affineChains m).X n ⟶ (affineChains m).X (n + 1))
    (Sigma.desc (fun v =>
      (vertexSet (delta m)).ιChainComplex v ≫ cone m (center v) 0))
    (fun n previous => Sigma.desc (fun v =>
      ((vertexSet (delta m)).ιChainComplex v -
        (vertexSet (delta m)).ιChainComplex v ≫ (affineChains m).d (n + 1) n ≫ previous) ≫
          cone m (center v) (n + 1)))

@[reassoc (attr := simp)] lemma iota_prism_zero {m : ℕ} (v : affineVertices m 0) :
    (vertexSet (delta m)).ιChainComplex v ≫ prism m 0 =
      (vertexSet (delta m)).ιChainComplex v ≫ cone m (center v) 0 := by
  simp [prism, SSet.ιChainComplex]

@[reassoc (attr := simp)] lemma iota_prism_succ {m n : ℕ} (v : affineVertices m (n + 1)) :
    (vertexSet (delta m)).ιChainComplex v ≫ prism m (n + 1) =
      ((vertexSet (delta m)).ιChainComplex v -
        (vertexSet (delta m)).ιChainComplex v ≫ (affineChains m).d (n + 1) n ≫ prism m n) ≫
          cone m (center v) (n + 1) := by
  simp [prism, SSet.ιChainComplex]

lemma prism_boundary_zero (m : ℕ) : prism m 0 ≫ (affineChains m).d 1 0 = 0 := by
  apply (vertexSet (delta m)).chainComplex_hom_ext
  intro v
  change affineVertices m 0 at v
  rw [← Category.assoc, iota_prism_zero, Category.assoc, cone_boundary_zero]
  have hv : (fun _ : Fin 1 => v 0) = v := by
    funext i
    fin_cases i
    rfl
  simp [Preadditive.comp_sub, augmentation, pointInclusion, SSet.ιChainComplex, hv]

private lemma prism_boundary_step (m n : ℕ)
    (hD : (affineChains m).d (n + 1) n ≫ prism m n ≫ (affineChains m).d (n + 1) n =
      (affineChains m).d (n + 1) n - (affineChains m).d (n + 1) n ≫ subdivision m n) :
    prism m (n + 1) ≫ (affineChains m).d (n + 2) (n + 1) =
      𝟙 _ - subdivision m (n + 1) - (affineChains m).d (n + 1) n ≫ prism m n := by
  apply (vertexSet (delta m)).chainComplex_hom_ext
  intro v
  change affineVertices m (n + 1) at v
  let a := (vertexSet (delta m)).ιChainComplex (R := coefficient) v
  have hh : (a - a ≫ (affineChains m).d (n + 1) n ≫ prism m n) ≫
      (affineChains m).d (n + 1) n =
      a ≫ (affineChains m).d (n + 1) n ≫ subdivision m n := by
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, hD,
      Preadditive.comp_sub]
    abel
  have hhc : (a - a ≫ (affineChains m).d (n + 1) n ≫ prism m n) ≫
      (affineChains m).d (n + 1) n ≫ cone m (center v) n =
      a ≫ (affineChains m).d (n + 1) n ≫ subdivision m n ≫ cone m (center v) n := by
    simpa only [Category.assoc] using congrArg
      (fun k : coefficient ⟶ (affineChains m).X n => k ≫ cone m (center v) n) hh
  dsimp only [a] at hhc
  rw [← Category.assoc, iota_prism_succ, Category.assoc, cone_boundary_succ,
    Preadditive.comp_sub, Category.comp_id]
  rw [hhc]
  simp only [Preadditive.comp_sub, Category.comp_id, iota_subdivision_succ]
  abel

lemma prism_boundary_succ (m n : ℕ) :
    prism m (n + 1) ≫ (affineChains m).d (n + 2) (n + 1) =
      𝟙 _ - subdivision m (n + 1) - (affineChains m).d (n + 1) n ≫ prism m n := by
  induction n with
  | zero =>
    apply prism_boundary_step
    simp [prism_boundary_zero, subdivision_zero]
  | succ n ih =>
    apply prism_boundary_step
    rw [ih, Preadditive.comp_sub, Preadditive.comp_sub, Category.comp_id]
    simp [← Category.assoc, HomologicalComplex.d_comp_d]


@[reassoc] lemma subdivision_natural {m k : ℕ}
    (f : ConvexSpace.AffineMap ℝ (delta m) (delta k)) (n : ℕ) :
    subdivision m n ≫ (affinePost f).f n = (affinePost f).f n ≫ subdivision k n := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (vertexSet (delta m)).chainComplex_hom_ext
    intro v
    change affineVertices m (n + 1) at v
    have hv : (vertexSet (delta m)).ιChainComplex v ≫ (affinePost f).f (n + 1) =
        (vertexSet (delta k)).ιChainComplex (f ∘ v) :=
      SSet.ι_chainComplexMap_f _ _ (vertexMap f) coefficient v
    rw [← Category.assoc, iota_subdivision_succ]
    simp only [Category.assoc]
    rw [cone_natural, ← Category.assoc (subdivision m n), ih, Category.assoc]
    rw [← Category.assoc ((affineChains m).d (n + 1) n),
      ← (affinePost f).comm (n + 1) n, Category.assoc]
    rw [← Category.assoc ((vertexSet (delta m)).ιChainComplex v), hv]
    rw [← center_natural f v, ← iota_subdivision_succ]
    rw [← hv, Category.assoc]

@[reassoc] lemma prism_natural {m k : ℕ}
    (f : ConvexSpace.AffineMap ℝ (delta m) (delta k)) (n : ℕ) :
    prism m n ≫ (affinePost f).f (n + 1) = (affinePost f).f n ≫ prism k n := by
  induction n with
  | zero =>
    apply (vertexSet (delta m)).chainComplex_hom_ext
    intro v
    change affineVertices m 0 at v
    have hv : (vertexSet (delta m)).ιChainComplex v ≫ (affinePost f).f 0 =
        (vertexSet (delta k)).ιChainComplex (f ∘ v) :=
      SSet.ι_chainComplexMap_f _ _ (vertexMap f) coefficient v
    rw [← Category.assoc, iota_prism_zero]
    simp only [Category.assoc]
    rw [cone_natural, ← Category.assoc, hv, ← center_natural f v,
      ← iota_prism_zero, ← hv, Category.assoc]
  | succ n ih =>
    apply (vertexSet (delta m)).chainComplex_hom_ext
    intro v
    change affineVertices m (n + 1) at v
    have hv : (vertexSet (delta m)).ιChainComplex v ≫ (affinePost f).f (n + 1) =
        (vertexSet (delta k)).ιChainComplex (f ∘ v) :=
      SSet.ι_chainComplexMap_f _ _ (vertexMap f) coefficient v
    rw [← Category.assoc, iota_prism_succ, Category.assoc, cone_natural,
      ← Category.assoc, Preadditive.sub_comp]
    simp only [Category.assoc]
    rw [ih]
    rw [← Category.assoc ((affineChains m).d (n + 1) n),
      ← (affinePost f).comm (n + 1) n, Category.assoc]
    rw [← Category.assoc ((vertexSet (delta m)).ιChainComplex v), hv]
    rw [← center_natural f v, ← iota_prism_succ, ← hv, Category.assoc]

end WP.Topology.RationalSubdivision
