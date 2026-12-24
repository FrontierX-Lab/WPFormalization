import Papers.WP.Proof.Topology.RationalAffineBarycentricSubdivision
import Mathlib.Algebra.Homology.Homotopy

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open WP.Topology.RationalSingularChains
open scoped Simplicial

namespace WP.Topology.RationalSubdivision

abbrev absolute (X : TopCat.{0}) := RelativeSingular.absoluteChain X
abbrev singularMap {X Y : TopCat.{0}} (f : X ⟶ Y) : absolute X ⟶ absolute Y :=
  SSet.chainComplexMap (TopCat.toSSet.map f) coefficient

@[reassoc (attr := simp)] lemma singularMap_comp {X Y Z : TopCat.{0}}
    (f : X ⟶ Y) (g : Y ⟶ Z) : singularMap f ≫ singularMap g = singularMap (f ≫ g) := by
  dsimp only [singularMap]
  rw [← Functor.map_comp, ← Functor.map_comp]

def identityVertices (n : ℕ) : affineVertices n n := StdSimplex.single

@[simp] lemma interpolate_identity (n : ℕ) (t : delta n) :
    interpolate (identityVertices n) t = t := StdSimplex.iConvexComb_single t

def simplexMap {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) : TopCat.of (delta n) ⟶ X :=
  TopCat.ofHom (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ)

@[simp] lemma simplexMap_postcompose {X Y : TopCat.{0}} (f : X ⟶ Y) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    simplexMap ((TopCat.toSSet.map f).app _ σ) = simplexMap σ ≫ f := rfl

lemma identity_pushforward {X : TopCat.{0}} {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
      (toAbsolute n).f n ≫ (singularMap (simplexMap σ)).f n =
        (TopCat.toSSet.obj X).ιChainComplex σ := by
  rw [← Category.assoc, SSet.ι_chainComplexMap_f, SSet.ι_chainComplexMap_f]
  congr 1
  apply (X.toSSetObjEquiv (Opposite.op ⦋n⦌)).injective
  change (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ).comp
      ⟨interpolate (identityVertices n), interpolate_continuous _⟩ =
    X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ
  apply ContinuousMap.ext
  intro t
  change (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) (interpolate (identityVertices n) t) =
    (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) t
  rw [interpolate_identity]

private def extendDegree {n q : ℕ}
    (a : ∀ m, (affineChains m).X n ⟶ (affineChains m).X q) (X : TopCat.{0}) :
    (absolute X).X n ⟶ (absolute X).X q :=
  Sigma.desc (fun σ => (vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
    a n ≫ (toAbsolute n).f q ≫ (singularMap (simplexMap σ)).f q)

@[reassoc] private lemma iota_extendDegree {n q : ℕ}
    (a : ∀ m, (affineChains m).X n ⟶ (affineChains m).X q) (X : TopCat.{0})
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex σ ≫ extendDegree a X =
      (vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
        a n ≫ (toAbsolute n).f q ≫ (singularMap (simplexMap σ)).f q := by
  simp [extendDegree, SSet.ιChainComplex]

@[reassoc] private lemma extendDegree_natural {n q : ℕ}
    (a : ∀ m, (affineChains m).X n ⟶ (affineChains m).X q)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    extendDegree a X ≫ (singularMap f).f q =
      (singularMap f).f n ≫ extendDegree a Y := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro σ
  simp only [← Category.assoc, iota_extendDegree, SSet.ι_chainComplexMap_f]
  simp only [Category.assoc, ← HomologicalComplex.comp_f, singularMap_comp,
    simplexMap_postcompose]

lemma identity_affinePost {m n : ℕ} (v : affineVertices m n) :
    (vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
      (affinePost (StdSimplex.affineMapMk v)).f n =
        (vertexSet (delta m)).ιChainComplex v := by
  rw [SSet.ι_chainComplexMap_f]
  congr 1
  funext i
  exact interpolate_vertex v i

@[simp] lemma simplexMap_affine {m n : ℕ} (v : affineVertices m n) :
    simplexMap ((affineSingularMap m).app _ v) =
      TopCat.ofHom (affineContinuous (StdSimplex.affineMapMk v)) := rfl

private lemma extendDegree_affine {n q : ℕ}
    (a : ∀ m, (affineChains m).X n ⟶ (affineChains m).X q)
    (ha : ∀ {m k} (f : ConvexSpace.AffineMap ℝ (delta m) (delta k)),
      a m ≫ (affinePost f).f q = (affinePost f).f n ≫ a k) (m : ℕ) :
    a m ≫ (toAbsolute m).f q =
      (toAbsolute m).f n ≫ extendDegree a (TopCat.of (delta m)) := by
  apply (vertexSet (delta m)).chainComplex_hom_ext
  intro v
  change affineVertices m n at v
  simp only [← Category.assoc]
  rw [SSet.ι_chainComplexMap_f, iota_extendDegree]
  rw [simplexMap_affine]
  have ht := congrArg
    (fun k : affineChains n ⟶ absolute (TopCat.of (delta m)) => k.f q)
    (toAbsolute_natural (StdSimplex.affineMapMk v))
  change (affinePost (StdSimplex.affineMapMk v)).f q ≫ (toAbsolute m).f q =
    (toAbsolute n).f q ≫
      (singularMap (TopCat.ofHom (affineContinuous (StdSimplex.affineMapMk v)))).f q at ht
  calc
    _ = ((vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
        (affinePost (StdSimplex.affineMapMk v)).f n) ≫ a m ≫ (toAbsolute m).f q := by
      rw [identity_affinePost, Category.assoc]
    _ = (vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
        a n ≫ (affinePost (StdSimplex.affineMapMk v)).f q ≫ (toAbsolute m).f q := by
      simpa only [Category.assoc] using congrArg
        (fun k : (affineChains n).X n ⟶ (affineChains m).X q =>
          (vertexSet (delta n)).ιChainComplex (identityVertices n) ≫ k ≫ (toAbsolute m).f q)
        (ha (StdSimplex.affineMapMk v)).symm
    _ = _ := by rw [ht]

def singularSubdivision (X : TopCat.{0}) (n : ℕ) :
    (absolute X).X n ⟶ (absolute X).X n := extendDegree (fun m => subdivision m n) X

def singularPrism (X : TopCat.{0}) (n : ℕ) :
    (absolute X).X n ⟶ (absolute X).X (n + 1) := extendDegree (fun m => prism m n) X

@[reassoc] lemma singularSubdivision_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    singularSubdivision X n ≫ (singularMap f).f n =
      (singularMap f).f n ≫ singularSubdivision Y n := extendDegree_natural _ f

@[reassoc] lemma singularPrism_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) :
    singularPrism X n ≫ (singularMap f).f (n + 1) =
      (singularMap f).f n ≫ singularPrism Y n := extendDegree_natural _ f


@[reassoc] lemma singularSubdivision_affine (m n : ℕ) :
    subdivision m n ≫ (toAbsolute m).f n =
      (toAbsolute m).f n ≫ singularSubdivision (TopCat.of (delta m)) n :=
  extendDegree_affine (fun m => subdivision m n) (fun f => subdivision_natural f n) m

@[reassoc] lemma singularPrism_affine (m n : ℕ) :
    prism m n ≫ (toAbsolute m).f (n + 1) =
      (toAbsolute m).f n ≫ singularPrism (TopCat.of (delta m)) n :=
  extendDegree_affine (fun m => prism m n) (fun f => prism_natural f n) m

/-- Naturality and the actual identity simplex determine every continuous-singular column. -/
private lemma natural_eq {n q : ℕ}
    (a b : ∀ X : TopCat.{0}, (absolute X).X n ⟶ (absolute X).X q)
    (ha : ∀ {X Y} (f : X ⟶ Y), a X ≫ (singularMap f).f q = (singularMap f).f n ≫ a Y)
    (hb : ∀ {X Y} (f : X ⟶ Y), b X ≫ (singularMap f).f q = (singularMap f).f n ≫ b Y)
    (hbase : (vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
        (toAbsolute n).f n ≫ a (TopCat.of (delta n)) =
      (vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
        (toAbsolute n).f n ≫ b (TopCat.of (delta n))) (X : TopCat.{0}) : a X = b X := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro σ
  calc
    _ = ((vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
        (toAbsolute n).f n ≫ (singularMap (simplexMap σ)).f n) ≫ a X := by
      rw [identity_pushforward]
    _ = ((vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
        (toAbsolute n).f n ≫ a (TopCat.of (delta n))) ≫
        (singularMap (simplexMap σ)).f q := by
      simp only [Category.assoc]
      rw [← ha]
    _ = ((vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
        (toAbsolute n).f n ≫ b (TopCat.of (delta n))) ≫
        (singularMap (simplexMap σ)).f q := by rw [hbase]
    _ = _ := by
      simp only [Category.assoc]
      rw [hb]
      simpa only [Category.assoc] using congrArg
        (fun k : coefficient ⟶ (absolute X).X n => k ≫ b X) (identity_pushforward σ)


private lemma natural_comp {p q r : ℕ}
    (a : ∀ X : TopCat.{0}, (absolute X).X p ⟶ (absolute X).X q)
    (b : ∀ X : TopCat.{0}, (absolute X).X q ⟶ (absolute X).X r)
    (ha : ∀ {X Y} (f : X ⟶ Y), a X ≫ (singularMap f).f q = (singularMap f).f p ≫ a Y)
    (hb : ∀ {X Y} (f : X ⟶ Y), b X ≫ (singularMap f).f r = (singularMap f).f q ≫ b Y)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (a X ≫ b X) ≫ (singularMap f).f r = (singularMap f).f p ≫ (a Y ≫ b Y) := by
  rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc]

private lemma natural_sub {p q : ℕ}
    (a b : ∀ X : TopCat.{0}, (absolute X).X p ⟶ (absolute X).X q)
    (ha : ∀ {X Y} (f : X ⟶ Y), a X ≫ (singularMap f).f q = (singularMap f).f p ≫ a Y)
    (hb : ∀ {X Y} (f : X ⟶ Y), b X ≫ (singularMap f).f q = (singularMap f).f p ≫ b Y)
    {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (a X - b X) ≫ (singularMap f).f q = (singularMap f).f p ≫ (a Y - b Y) := by
  rw [Preadditive.sub_comp, ha, hb, Preadditive.comp_sub]

private lemma differential_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (p q : ℕ) :
    (absolute X).d p q ≫ (singularMap f).f q =
      (singularMap f).f p ≫ (absolute Y).d p q := ((singularMap f).comm p q).symm

@[simp] lemma singularSubdivision_zero (X : TopCat.{0}) : singularSubdivision X 0 = 𝟙 _ := by
  apply (TopCat.toSSet.obj X).chainComplex_hom_ext
  intro σ
  change (TopCat.toSSet.obj X).ιChainComplex σ ≫
    extendDegree (fun m => subdivision m 0) X = _
  rw [iota_extendDegree]
  simp only [subdivision_zero, Category.id_comp]
  exact identity_pushforward σ

lemma singularSubdivision_boundary (X : TopCat.{0}) (n : ℕ) :
    singularSubdivision X (n + 1) ≫ (absolute X).d (n + 1) n =
      (absolute X).d (n + 1) n ≫ singularSubdivision X n := by
  apply natural_eq
    (fun X => singularSubdivision X (n + 1) ≫ (absolute X).d (n + 1) n)
    (fun X => (absolute X).d (n + 1) n ≫ singularSubdivision X n)
    (natural_comp _ _ (fun f => singularSubdivision_natural f (n + 1))
      (fun f => differential_natural f (n + 1) n))
    (natural_comp _ _ (fun f => differential_natural f (n + 1) n)
      (fun f => singularSubdivision_natural f n))
  have h (m : ℕ) :
      (toAbsolute m).f (n + 1) ≫
        (singularSubdivision (TopCat.of (delta m)) (n + 1) ≫
          (absolute (TopCat.of (delta m))).d (n + 1) n) =
      (toAbsolute m).f (n + 1) ≫
        ((absolute (TopCat.of (delta m))).d (n + 1) n ≫
          singularSubdivision (TopCat.of (delta m)) n) := by
    rw [← Category.assoc, ← singularSubdivision_affine, Category.assoc,
      (toAbsolute m).comm (n + 1) n, ← Category.assoc, subdivision_boundary,
      Category.assoc, singularSubdivision_affine, ← Category.assoc,
      ← (toAbsolute m).comm (n + 1) n, Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun k => (vertexSet (delta (n + 1))).ιChainComplex (identityVertices (n + 1)) ≫ k)
    (h (n + 1))

def singularSubdivisionChain (X : TopCat.{0}) : absolute X ⟶ absolute X :=
  ChainComplex.ofHom (singularSubdivision X) (singularSubdivision_boundary X)

lemma singularPrism_boundary_zero (X : TopCat.{0}) :
    singularPrism X 0 ≫ (absolute X).d 1 0 = 0 := by
  apply natural_eq
    (fun X => singularPrism X 0 ≫ (absolute X).d 1 0) (fun _ => 0)
    (natural_comp _ _ (fun f => singularPrism_natural f 0)
      (fun f => differential_natural f 1 0)) (fun f => by simp)
  have h : (toAbsolute 0).f 0 ≫ singularPrism (TopCat.of (delta 0)) 0 ≫
      (absolute (TopCat.of (delta 0))).d 1 0 = 0 := by
    rw [← Category.assoc, ← singularPrism_affine, Category.assoc,
      (toAbsolute 0).comm 1 0, ← Category.assoc, prism_boundary_zero, zero_comp]
  simpa only [Category.assoc, comp_zero] using congrArg
    (fun k => (vertexSet (delta 0)).ιChainComplex (identityVertices 0) ≫ k) h

lemma singularPrism_boundary_succ (X : TopCat.{0}) (n : ℕ) :
    singularPrism X (n + 1) ≫ (absolute X).d (n + 2) (n + 1) =
      𝟙 _ - singularSubdivision X (n + 1) -
        (absolute X).d (n + 1) n ≫ singularPrism X n := by
  apply natural_eq
    (fun X => singularPrism X (n + 1) ≫ (absolute X).d (n + 2) (n + 1))
    (fun X => 𝟙 _ - singularSubdivision X (n + 1) -
      (absolute X).d (n + 1) n ≫ singularPrism X n)
    (natural_comp _ _ (fun f => singularPrism_natural f (n + 1))
      (fun f => differential_natural f (n + 2) (n + 1)))
    (natural_sub
      (fun X => 𝟙 ((absolute X).X (n + 1)) - singularSubdivision X (n + 1))
      (fun X => (absolute X).d (n + 1) n ≫ singularPrism X n)
      (natural_sub (fun X => 𝟙 ((absolute X).X (n + 1)))
        (fun X => singularSubdivision X (n + 1)) (fun f => by simp)
        (fun f => singularSubdivision_natural f (n + 1)))
      (natural_comp _ _ (fun f => differential_natural f (n + 1) n)
        (fun f => singularPrism_natural f n)))
  have h (m : ℕ) :
      (toAbsolute m).f (n + 1) ≫ singularPrism (TopCat.of (delta m)) (n + 1) ≫
          (absolute (TopCat.of (delta m))).d (n + 2) (n + 1) =
      (toAbsolute m).f (n + 1) ≫
        (𝟙 _ - singularSubdivision (TopCat.of (delta m)) (n + 1) -
          (absolute (TopCat.of (delta m))).d (n + 1) n ≫
            singularPrism (TopCat.of (delta m)) n) := by
    rw [← Category.assoc, ← singularPrism_affine, Category.assoc,
      (toAbsolute m).comm (n + 2) (n + 1), ← Category.assoc, prism_boundary_succ]
    simp only [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_sub, Category.comp_id,
      Category.assoc]
    rw [singularSubdivision_affine, singularPrism_affine,
      ← Category.assoc ((affineChains m).d (n + 1) n),
      ← (toAbsolute m).comm (n + 1) n, Category.assoc]
  simpa only [Category.assoc] using congrArg
    (fun k => (vertexSet (delta (n + 1))).ιChainComplex (identityVertices (n + 1)) ≫ k)
    (h (n + 1))


private def homotopyComponents (C : ChainComplex (ModuleCat ℚ) ℕ)
    (p : ∀ n, C.X n ⟶ C.X (n + 1)) (i j : ℕ) : C.X i ⟶ C.X j :=
  if h : i + 1 = j then p i ≫ eqToHom (congrArg C.X h) else 0

@[simp] private lemma homotopyComponents_succ (C : ChainComplex (ModuleCat ℚ) ℕ)
    (p : ∀ n, C.X n ⟶ C.X (n + 1)) (i : ℕ) :
    homotopyComponents C p i (i + 1) = p i := by simp [homotopyComponents]

private def homotopyFromComponents (C : ChainComplex (ModuleCat ℚ) ℕ) (s : C ⟶ C)
    (p : ∀ n, C.X n ⟶ C.X (n + 1))
    (h0 : p 0 ≫ C.d 1 0 = 𝟙 _ - s.f 0)
    (hs : ∀ n, p (n + 1) ≫ C.d (n + 2) (n + 1) +
      C.d (n + 1) n ≫ p n = 𝟙 _ - s.f (n + 1)) : Homotopy (𝟙 C) s where
  hom := homotopyComponents C p
  zero i j h := by
    have hh : ¬ i + 1 = j := h
    simp only [homotopyComponents, dite_eq_right hh]
  comm i := by
    cases i with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]
      simp only [HomologicalComplex.id_f, homotopyComponents_succ, zero_add]
      rw [h0]
      abel
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
      simp only [HomologicalComplex.id_f, homotopyComponents_succ]
      have h := hs n
      calc
        𝟙 _ = (𝟙 _ - s.f (n + 1)) + s.f (n + 1) := by abel
        _ = (p (n + 1) ≫ C.d (n + 2) (n + 1) +
            C.d (n + 1) n ≫ p n) + s.f (n + 1) := by rw [h]
        _ = _ := by abel

/-- The actual global chain homotopy, with the proved nonnormalised prism components. -/
def singularSubdivisionHomotopy (X : TopCat.{0}) :
    Homotopy (𝟙 (absolute X)) (singularSubdivisionChain X) :=
  homotopyFromComponents (absolute X) (singularSubdivisionChain X) (singularPrism X)
    (by simp [singularPrism_boundary_zero, singularSubdivisionChain])
    (fun n => by
      change singularPrism X (n + 1) ≫ (absolute X).d (n + 2) (n + 1) +
        (absolute X).d (n + 1) n ≫ singularPrism X n = 𝟙 _ - singularSubdivision X (n + 1)
      rw [singularPrism_boundary_succ]
      abel)

lemma singularSubdivision_homology (X : TopCat.{0}) (n : ℕ) :
    HomologicalComplex.homologyMap (singularSubdivisionChain X) n = 𝟙 _ := by
  simpa using ((singularSubdivisionHomotopy X).homologyMap_eq n).symm


private def selectedPiece {ι : Type} (X : TopCat.{0}) (U : ι → Set X) {n : ℕ}
    (σ : (smallSing X U).toSSet _⦋n⦌) : ι :=
  ((mem_smallSing X U (Opposite.op ⦋n⦌) σ.val).mp σ.property).choose

private lemma selectedPiece_range {ι : Type} (X : TopCat.{0}) (U : ι → Set X) {n : ℕ}
    (σ : (smallSing X U).toSSet _⦋n⦌) :
    Set.range (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ.val) ⊆ U (selectedPiece X U σ) :=
  ((mem_smallSing X U (Opposite.op ⦋n⦌) σ.val).mp σ.property).choose_spec

private def pieceMap {ι : Type} (X : TopCat.{0}) (U : ι → Set X) {n : ℕ}
    (σ : (smallSing X U).toSSet _⦋n⦌) :
    TopCat.of (delta n) ⟶ TopCat.of (U (selectedPiece X U σ)) :=
  TopCat.ofHom ⟨fun t => ⟨X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ.val t,
    selectedPiece_range X U σ ⟨t, rfl⟩⟩,
      (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ.val).continuous.subtype_mk _⟩

/-- A whole actual simplex factors through a chosen piece; the eventual chain image is unique. -/
private def smallSimplexLift {ι : Type} (X : TopCat.{0}) (U : ι → Set X) {n : ℕ}
    (σ : (smallSing X U).toSSet _⦋n⦌) :
    absolute (TopCat.of (delta n)) ⟶ smallChain X U :=
  singularMap (pieceMap X U σ) ≫
    (subsetImageChainIso X (U (selectedPiece X U σ))).hom ≫
      subMap (show singularSubset X (U (selectedPiece X U σ)) ≤ smallSing X U
        from by
          unfold smallSing
          exact le_iSup (fun i : ι => singularSubset X (U i)) (selectedPiece X U σ))

@[reassoc] private lemma smallSimplexLift_inclusion {ι : Type} (X : TopCat.{0})
    (U : ι → Set X) {n : ℕ} (σ : (smallSing X U).toSSet _⦋n⦌) :
    smallSimplexLift X U σ ≫ smallInclusion X U = singularMap (simplexMap σ.val) := by
  dsimp only [smallSimplexLift, smallInclusion]
  rw [Category.assoc, Category.assoc, subMap_inclusion, subsetImageChainIso_inclusion]
  change singularMap (pieceMap X U σ) ≫
    singularMap (TopPair.ofSubset (U (selectedPiece X U σ))).map =
      singularMap (simplexMap σ.val)
  rw [singularMap_comp]
  congr 1

private def restrictDegree {n q : ℕ}
    (a : ∀ m, (affineChains m).X n ⟶ (affineChains m).X q)
    {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    (smallChain X U).X n ⟶ (smallChain X U).X q :=
  Sigma.desc (fun σ => (vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
    a n ≫ (toAbsolute n).f q ≫ (smallSimplexLift X U σ).f q)

@[reassoc] private lemma iota_restrictDegree {n q : ℕ}
    (a : ∀ m, (affineChains m).X n ⟶ (affineChains m).X q)
    {ι : Type} (X : TopCat.{0}) (U : ι → Set X) (σ : (smallSing X U).toSSet _⦋n⦌) :
    (smallSing X U).toSSet.ιChainComplex σ ≫ restrictDegree a X U =
      (vertexSet (delta n)).ιChainComplex (identityVertices n) ≫
        a n ≫ (toAbsolute n).f q ≫ (smallSimplexLift X U σ).f q := by
  simp [restrictDegree, SSet.ιChainComplex]

@[reassoc] private lemma restrictDegree_inclusion {n q : ℕ}
    (a : ∀ m, (affineChains m).X n ⟶ (affineChains m).X q)
    {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    restrictDegree a X U ≫ (smallInclusion X U).f q =
      (smallInclusion X U).f n ≫ extendDegree a X := by
  apply (smallSing X U).toSSet.chainComplex_hom_ext
  intro σ
  simp only [← Category.assoc]
  rw [iota_restrictDegree, SSet.ι_chainComplexMap_f, iota_extendDegree]
  simp only [Category.assoc, ← HomologicalComplex.comp_f, smallSimplexLift_inclusion]
  rfl

def smallSubdivisionDegree {ι : Type} (X : TopCat.{0}) (U : ι → Set X) (n : ℕ) :
    (smallChain X U).X n ⟶ (smallChain X U).X n :=
  restrictDegree (fun m => subdivision m n) X U

def smallPrismDegree {ι : Type} (X : TopCat.{0}) (U : ι → Set X) (n : ℕ) :
    (smallChain X U).X n ⟶ (smallChain X U).X (n + 1) :=
  restrictDegree (fun m => prism m n) X U

@[reassoc] lemma smallSubdivision_inclusion {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (n : ℕ) : smallSubdivisionDegree X U n ≫ (smallInclusion X U).f n =
      (smallInclusion X U).f n ≫ singularSubdivision X n := restrictDegree_inclusion _ X U

@[reassoc] lemma smallPrism_inclusion {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (n : ℕ) : smallPrismDegree X U n ≫ (smallInclusion X U).f (n + 1) =
      (smallInclusion X U).f n ≫ singularPrism X n := restrictDegree_inclusion _ X U


@[simp] lemma smallSubdivision_zero {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    smallSubdivisionDegree X U 0 = 𝟙 _ := by
  apply (cancel_mono ((smallInclusion X U).f 0)).mp
  rw [smallSubdivision_inclusion, singularSubdivision_zero, Category.comp_id, Category.id_comp]

lemma smallSubdivision_boundary {ι : Type} (X : TopCat.{0}) (U : ι → Set X) (n : ℕ) :
    smallSubdivisionDegree X U (n + 1) ≫ (smallChain X U).d (n + 1) n =
      (smallChain X U).d (n + 1) n ≫ smallSubdivisionDegree X U n := by
  apply (cancel_mono ((smallInclusion X U).f n)).mp
  calc
    _ = smallSubdivisionDegree X U (n + 1) ≫
        (smallInclusion X U).f (n + 1) ≫ (absolute X).d (n + 1) n := by
      rw [Category.assoc, ← (smallInclusion X U).comm (n + 1) n]
    _ = (smallInclusion X U).f (n + 1) ≫ singularSubdivision X (n + 1) ≫
        (absolute X).d (n + 1) n := by
      rw [← Category.assoc, smallSubdivision_inclusion, Category.assoc]
    _ = (smallInclusion X U).f (n + 1) ≫ (absolute X).d (n + 1) n ≫
        singularSubdivision X n := by rw [singularSubdivision_boundary]
    _ = (smallChain X U).d (n + 1) n ≫ (smallInclusion X U).f n ≫
        singularSubdivision X n := by
      rw [← Category.assoc, (smallInclusion X U).comm (n + 1) n, Category.assoc]
    _ = _ := by rw [Category.assoc, smallSubdivision_inclusion]

def smallSubdivisionChain {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    smallChain X U ⟶ smallChain X U :=
  ChainComplex.ofHom (smallSubdivisionDegree X U) (smallSubdivision_boundary X U)

@[reassoc] lemma smallSubdivisionChain_inclusion {ι : Type} (X : TopCat.{0})
    (U : ι → Set X) :
    smallSubdivisionChain X U ≫ smallInclusion X U =
      smallInclusion X U ≫ singularSubdivisionChain X := by
  apply HomologicalComplex.hom_ext
  intro n
  exact smallSubdivision_inclusion X U n

lemma smallPrism_boundary_zero {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    smallPrismDegree X U 0 ≫ (smallChain X U).d 1 0 = 0 := by
  apply (cancel_mono ((smallInclusion X U).f 0)).mp
  rw [Category.assoc, ← (smallInclusion X U).comm 1 0,
    ← Category.assoc, smallPrism_inclusion, Category.assoc]
  simp [singularPrism_boundary_zero]

lemma smallPrism_identity_succ {ι : Type} (X : TopCat.{0}) (U : ι → Set X) (n : ℕ) :
    smallPrismDegree X U (n + 1) ≫ (smallChain X U).d (n + 2) (n + 1) +
        (smallChain X U).d (n + 1) n ≫ smallPrismDegree X U n =
      𝟙 _ - smallSubdivisionDegree X U (n + 1) := by
  apply (cancel_mono ((smallInclusion X U).f (n + 1))).mp
  have hA : (smallPrismDegree X U (n + 1) ≫ (smallChain X U).d (n + 2) (n + 1)) ≫
      (smallInclusion X U).f (n + 1) =
      (smallInclusion X U).f (n + 1) ≫ singularPrism X (n + 1) ≫
        (absolute X).d (n + 2) (n + 1) := by
    rw [Category.assoc, ← (smallInclusion X U).comm (n + 2) (n + 1),
      ← Category.assoc, smallPrism_inclusion, Category.assoc]
  have hB : ((smallChain X U).d (n + 1) n ≫ smallPrismDegree X U n) ≫
      (smallInclusion X U).f (n + 1) =
      (smallInclusion X U).f (n + 1) ≫ (absolute X).d (n + 1) n ≫
        singularPrism X n := by
    rw [Category.assoc, smallPrism_inclusion,
      ← Category.assoc, ← (smallInclusion X U).comm (n + 1) n, Category.assoc]
  have h : singularPrism X (n + 1) ≫ (absolute X).d (n + 2) (n + 1) +
      (absolute X).d (n + 1) n ≫ singularPrism X n = 𝟙 _ - singularSubdivision X (n + 1) := by
    rw [singularPrism_boundary_succ]
    abel
  rw [Preadditive.add_comp, hA, hB, ← Preadditive.comp_add, h]
  simp [Preadditive.comp_sub, Preadditive.sub_comp, smallSubdivision_inclusion]

/-- Restriction of the same proven prism, not a small-chain comparison inverse. -/
def smallSubdivisionHomotopy {ι : Type} (X : TopCat.{0}) (U : ι → Set X) :
    Homotopy (𝟙 (smallChain X U)) (smallSubdivisionChain X U) :=
  homotopyFromComponents (smallChain X U) (smallSubdivisionChain X U)
    (smallPrismDegree X U)
    (by simp [smallPrism_boundary_zero, smallSubdivisionChain])
    (smallPrism_identity_succ X U)

lemma singularSubdivision_preserves_small {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (n : ℕ) (c : (absolute X).X n) (hc : c ∈ Set.range ((smallInclusion X U).f n)) :
    singularSubdivision X n c ∈ Set.range ((smallInclusion X U).f n) := by
  obtain ⟨b, rfl⟩ := hc
  refine ⟨smallSubdivisionDegree X U n b, ?_⟩
  exact congrArg (fun f => f b) (smallSubdivision_inclusion X U n)

lemma singularPrism_preserves_small {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (n : ℕ) (c : (absolute X).X n) (hc : c ∈ Set.range ((smallInclusion X U).f n)) :
    singularPrism X n c ∈ Set.range ((smallInclusion X U).f (n + 1)) := by
  obtain ⟨b, rfl⟩ := hc
  refine ⟨smallPrismDegree X U n b, ?_⟩
  exact congrArg (fun f => f b) (smallPrism_inclusion X U n)


private lemma extendDegree_simplex_support {n q : ℕ}
    (a : ∀ m, (affineChains m).X n ⟶ (affineChains m).X q) (X : TopCat.{0})
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (τ : (TopCat.toSSet.obj X) _⦋q⦌)
    (h : (coordinates (TopCat.toSSet.obj X) q).hom
      (extendDegree a X (generator (TopCat.toSSet.obj X) σ)) τ ≠ 0) :
    Set.range (X.toSSetObjEquiv (Opposite.op ⦋q⦌) τ) ⊆
      Set.range (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) := by
  let U : Unit → Set X := fun _ => Set.range (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ)
  have hs : σ ∈ (smallSing X U).obj (Opposite.op ⦋n⦌) :=
    (mem_smallSing X U _ σ).mpr ⟨(), Set.Subset.rfl⟩
  let σsmall : (smallSing X U).toSSet _⦋n⦌ := ⟨σ, hs⟩
  let b := generator (smallSing X U).toSSet σsmall
  have hb : (smallInclusion X U).f n b = generator (TopCat.toSSet.obj X) σ :=
    map_generator (smallSing X U).ι σsmall
  have hc : extendDegree a X (generator (TopCat.toSSet.obj X) σ) ∈
      Set.range ((smallInclusion X U).f q) := by
    refine ⟨restrictDegree a X U b, ?_⟩
    have hh := congrArg (fun f => f b) (restrictDegree_inclusion a X U)
    change (smallInclusion X U).f q (restrictDegree a X U b) =
      extendDegree a X ((smallInclusion X U).f n b) at hh
    rw [hb] at hh
    exact hh
  obtain ⟨i, hi⟩ := (small_support_iff X U q _).mp hc τ h
  exact hi

/-- Every surviving subdivision simplex stays inside the original continuous simplex image. -/
lemma singularSubdivision_simplex_support (X : TopCat.{0}) {n : ℕ}
    (σ τ : (TopCat.toSSet.obj X) _⦋n⦌)
    (h : (coordinates (TopCat.toSSet.obj X) n).hom
      (singularSubdivision X n (generator (TopCat.toSSet.obj X) σ)) τ ≠ 0) :
    Set.range (X.toSSetObjEquiv (Opposite.op ⦋n⦌) τ) ⊆
      Set.range (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) :=
  extendDegree_simplex_support _ X σ τ h

/-- The actual prism has the same image control, despite raising chain degree. -/
lemma singularPrism_simplex_support (X : TopCat.{0}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (τ : (TopCat.toSSet.obj X) _⦋n + 1⦌)
    (h : (coordinates (TopCat.toSSet.obj X) (n + 1)).hom
      (singularPrism X n (generator (TopCat.toSSet.obj X) σ)) τ ≠ 0) :
    Set.range (X.toSSetObjEquiv (Opposite.op ⦋n + 1⦌) τ) ⊆
      Set.range (X.toSSetObjEquiv (Opposite.op ⦋n⦌) σ) :=
  extendDegree_simplex_support _ X σ τ h

end WP.Topology.RationalSubdivision
