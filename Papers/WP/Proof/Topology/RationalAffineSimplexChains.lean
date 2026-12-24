import Papers.WP.Proof.Topology.RationalSmallRelativeComparison
import Mathlib.Geometry.Convex.ConvexSpace.AffineMap
import Mathlib.Geometry.Convex.ConvexSpace.ModuleTopology
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open WP.Topology.RationalSingularChains
open scoped Simplicial

namespace WP.Topology.RationalSubdivision

abbrev delta (m : ℕ) := StdSimplex ℝ (Fin (m + 1))

/-- Ordered vertices, with no independence or nondegeneracy condition. -/
abbrev vertexSet (V : Type) : SSet.{0} where
  obj Δ := Fin (Δ.unop.len + 1) → V
  map f := ↾fun v i => v (f.unop.toOrderHom i)
  map_id _ := rfl
  map_comp _ _ := rfl

def vertexMap {V W : Type} (f : V → W) : vertexSet V ⟶ vertexSet W where
  app _ := ↾fun v => f ∘ v
  naturality _ _ _ := rfl

abbrev affineVertices (m n : ℕ) := Fin (n + 1) → delta m
abbrev affineChains (m : ℕ) := chains (vertexSet (delta m))

lemma vertex_face {V : Type} {n : ℕ} (v : Fin (n + 2) → V) (i : Fin (n + 2)) :
    (vertexSet V).δ i v = v ∘ i.succAbove := rfl

/-- The actual affine interpolation, before passage to singular simplices. -/
def interpolate {m n : ℕ} (v : affineVertices m n) : delta n → delta m :=
  StdSimplex.affineMapMk v


@[simp] lemma interpolate_vertex {m n : ℕ} (v : affineVertices m n) (i : Fin (n + 1)) :
    interpolate v (StdSimplex.single i) = v i :=
  StdSimplex.affineMapMk_single v i

lemma interpolate_weights {m n : ℕ} (v : affineVertices m n) (t : delta n)
    (j : Fin (m + 1)) :
    (interpolate v t).weights j = ∑ i, t.weights i * (v i).weights j := by
  classical
  have h : (interpolate v t).weights =
      t.weights.sum (fun i r => r • (v i).weights) := by
    simp [interpolate, StdSimplex.affineMapMk_apply, iConvexComb,
      StdSimplex.weights_sConvexComb, Finsupp.sum_mapDomain_index, add_smul]
  rw [h, Finsupp.sum_fintype _ _ (by simp)]
  simp

lemma interpolate_continuous {m n : ℕ} (v : affineVertices m n) :
    Continuous (interpolate v) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (m + 1))).continuous_iff.mpr
  apply continuous_pi
  intro j
  change Continuous (fun t : delta n => (interpolate v t).weights j)
  simp only [interpolate_weights]
  fun_prop

lemma interpolate_precompose {m n k : ℕ} (v : affineVertices m n)
    (f : Fin (k + 1) → Fin (n + 1)) (t : delta k) :
    interpolate (v ∘ f) t = interpolate v (StdSimplex.map f t) := by
  exact (iConvexComb_map t f v).symm

lemma interpolate_postcompose {m k n : ℕ}
    (f : ConvexSpace.AffineMap ℝ (delta m) (delta k)) (v : affineVertices m n)
    (t : delta n) : f (interpolate v t) = interpolate (f ∘ v) t :=
  f.isAffineMap.map_iConvexComb t v

/-- The actual singular simplex, with its genuine continuity proof. -/
def affineSingularMap (m : ℕ) :
    vertexSet (delta m) ⟶ TopCat.toSSet.obj (TopCat.of (delta m)) where
  app Δ := ↾fun v => ((TopCat.of (delta m)).toSSetObjEquiv Δ).symm
    ⟨interpolate v, interpolate_continuous v⟩
  naturality Δ Δ' f := by
    ext v
    apply ((TopCat.of (delta m)).toSSetObjEquiv Δ').injective
    apply ContinuousMap.ext
    intro t
    exact interpolate_precompose v f.unop.toOrderHom t

instance affineSingularMap_mono (m : ℕ) : Mono (affineSingularMap m) := by
  rw [NatTrans.mono_iff_mono_app]
  intro Δ
  apply (mono_iff_injective _).mpr
  intro v w h
  funext i
  have hh := congrArg (fun σ =>
    (TopCat.of (delta m)).toSSetObjEquiv Δ σ (StdSimplex.single i)) h
  simpa [affineSingularMap] using hh

abbrev affineImage (m : ℕ) :
    (TopCat.toSSet.obj (TopCat.of (delta m))).Subcomplex :=
  SSet.Subcomplex.range (affineSingularMap m)

/-- The tuple model is literally the original subcomplex of affine singular simplices. -/
def affineImageIso (m : ℕ) : vertexSet (delta m) ≅ (affineImage m).toSSet :=
  asIso (SSet.Subcomplex.toRange (affineSingularMap m))

abbrev toAbsolute (m : ℕ) :
    affineChains m ⟶ RelativeSingular.absoluteChain (TopCat.of (delta m)) :=
  SSet.chainComplexMap (affineSingularMap m) coefficient

instance toAbsolute_mono (m : ℕ) : Mono (toAbsolute m) :=
  inferInstanceAs (Mono (SSet.chainComplexMap (SSetPair.of (affineSingularMap m)).hom coefficient))

/-- The actual chain generator in the identified affine subcomplex. -/
abbrev affineGenerator {m n : ℕ} (v : affineVertices m n) :
    (affineChains m).X n := generator (vertexSet (delta m)) v

abbrev affineCoordinates (m n : ℕ) :
    (affineChains m).X n ≅ ModuleCat.of ℚ (affineVertices m n →₀ ℚ) :=
  coordinates (vertexSet (delta m)) n

def augmentation (m : ℕ) : (affineChains m).X 0 ⟶ coefficient :=
  Sigma.desc (fun _ => 𝟙 coefficient)

@[simp] lemma augmentation_generator {m : ℕ} (v : affineVertices m 0) :
    augmentation m (affineGenerator v) = 1 := by
  have h : (vertexSet (delta m)).ιChainComplex v ≫ augmentation m = 𝟙 coefficient := by
    simp [augmentation, SSet.ιChainComplex]
  exact congrArg (fun f : coefficient ⟶ coefficient => f 1) h

lemma augmentation_boundary (m : ℕ) :
    (affineChains m).d 1 0 ≫ augmentation m = 0 := by
  apply (vertexSet (delta m)).chainComplex_hom_ext
  intro v
  rw [← Category.assoc, SSet.ιChainComplex_d]
  simp [augmentation, SSet.ιChainComplex, Fin.sum_univ_two]


abbrev affinePost {m k : ℕ} (f : delta m → delta k) : affineChains m ⟶ affineChains k :=
  SSet.chainComplexMap (vertexMap f) coefficient

def affineContinuous {m k : ℕ} (f : ConvexSpace.AffineMap ℝ (delta m) (delta k)) :
    C(delta m, delta k) :=
  ⟨f, by
    obtain ⟨v, rfl⟩ := StdSimplex.affineMapMk_surjective f
    exact interpolate_continuous v⟩

lemma affineSingularMap_natural {m k : ℕ}
    (f : ConvexSpace.AffineMap ℝ (delta m) (delta k)) :
    vertexMap f ≫ affineSingularMap k =
      affineSingularMap m ≫ TopCat.toSSet.map (TopCat.ofHom (affineContinuous f)) := by
  ext Δ v
  apply ((TopCat.of (delta k)).toSSetObjEquiv Δ).injective
  apply ContinuousMap.ext
  intro t
  exact (interpolate_postcompose f v t).symm

@[reassoc] lemma toAbsolute_natural {m k : ℕ}
    (f : ConvexSpace.AffineMap ℝ (delta m) (delta k)) :
    affinePost f ≫ toAbsolute k = toAbsolute m ≫
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom (affineContinuous f))) coefficient := by
  dsimp only [affinePost, toAbsolute]
  rw [← Functor.map_comp, ← Functor.map_comp, affineSingularMap_natural]

@[reassoc] lemma augmentation_natural {m k : ℕ} (f : delta m → delta k) :
    (affinePost f).f 0 ≫ augmentation k = augmentation m := by
  apply (vertexSet (delta m)).chainComplex_hom_ext
  intro v
  rw [← Category.assoc, SSet.ι_chainComplexMap_f]
  simp [augmentation, SSet.ιChainComplex]

end WP.Topology.RationalSubdivision
