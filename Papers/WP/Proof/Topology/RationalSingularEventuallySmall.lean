import Papers.WP.Proof.Topology.RationalSubdivisionMesh

set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Convexity
open WP.Topology.RationalSingularChains
open scoped Simplicial Topology

namespace WP.Topology.RationalSubdivision

def singularSubdivisionPower (X : TopCat.{0}) : ℕ → (absolute X ⟶ absolute X) :=
  Nat.rec (𝟙 _) (fun _ previous => previous ≫ singularSubdivisionChain X)

@[simp] lemma singularSubdivisionPower_zero (X : TopCat.{0}) :
    singularSubdivisionPower X 0 = 𝟙 _ := rfl

lemma singularSubdivisionPower_succ_apply (X : TopCat.{0}) (n k : ℕ)
    (c : (absolute X).X n) :
    (singularSubdivisionPower X (k + 1)).f n c =
      singularSubdivision X n ((singularSubdivisionPower X k).f n c) := rfl

lemma singularSubdivisionPower_natural {X Y : TopCat.{0}} (f : X ⟶ Y) (k : ℕ) :
    singularSubdivisionPower X k ≫ singularMap f =
      singularMap f ≫ singularSubdivisionPower Y k := by
  have hn : singularSubdivisionChain X ≫ singularMap f =
      singularMap f ≫ singularSubdivisionChain Y := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact singularSubdivision_natural f n
  induction k with
  | zero => simp
  | succ k ih =>
    change (singularSubdivisionPower X k ≫ singularSubdivisionChain X) ≫ singularMap f =
      singularMap f ≫ (singularSubdivisionPower Y k ≫ singularSubdivisionChain Y)
    rw [Category.assoc, hn, ← Category.assoc, ih, Category.assoc]

lemma affineSubdivisionPower_toAbsolute (m k : ℕ) :
    affineSubdivisionPower m k ≫ toAbsolute m =
      toAbsolute m ≫ singularSubdivisionPower (TopCat.of (delta m)) k := by
  have hn : subdivisionChain m ≫ toAbsolute m =
      toAbsolute m ≫ singularSubdivisionChain (TopCat.of (delta m)) := by
    apply HomologicalComplex.Hom.ext
    funext n
    exact singularSubdivision_affine m n
  induction k with
  | zero => simp
  | succ k ih =>
    change (affineSubdivisionPower m k ≫ subdivisionChain m) ≫ toAbsolute m =
      toAbsolute m ≫
        (singularSubdivisionPower (TopCat.of (delta m)) k ≫
          singularSubdivisionChain (TopCat.of (delta m)))
    rw [Category.assoc, hn, ← Category.assoc, ih, Category.assoc]

lemma singularSubdivisionPower_generator (X : TopCat.{0}) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) (k : ℕ) :
    (singularSubdivisionPower X k).f n (generator (TopCat.toSSet.obj X) σ) =
      (singularMap (simplexMap σ)).f n ((toAbsolute n).f n
        ((affineSubdivisionPower n k).f n (affineGenerator (identityVertices n)))) := by
  have hi := congrArg (fun f : coefficient ⟶ (absolute X).X n => f 1)
    (identity_pushforward σ)
  change (singularMap (simplexMap σ)).f n
      ((toAbsolute n).f n (affineGenerator (identityVertices n))) =
        generator (TopCat.toSSet.obj X) σ at hi
  rw [← hi]
  have hn := congrArg (fun f => f.f n)
    (singularSubdivisionPower_natural (simplexMap σ) k)
  have ha := congrArg (fun f => f.f n) (affineSubdivisionPower_toAbsolute n k)
  change (singularSubdivisionPower (TopCat.of (delta n)) k).f n ≫
      (singularMap (simplexMap σ)).f n =
    (singularMap (simplexMap σ)).f n ≫ (singularSubdivisionPower X k).f n at hn
  change (affineSubdivisionPower n k).f n ≫ (toAbsolute n).f n =
      (toAbsolute n).f n ≫ (singularSubdivisionPower (TopCat.of (delta n)) k).f n at ha
  exact congrArg (fun f => f ((toAbsolute n).f n
    (affineGenerator (identityVertices n)))) hn.symm |>.trans
      (congrArg (fun c => (singularMap (simplexMap σ)).f n c)
        (congrArg (fun f => f (affineGenerator (identityVertices n))) ha.symm))


lemma simplex_eventually_small {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hcover : ∀ x : X, ∃ i, x ∈ interior (U i)) {n : ℕ}
    (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    ∃ K : ℕ, ∀ k ≥ K, (singularSubdivisionPower X k).f n
      (generator (TopCat.toSSet.obj X) σ) ∈ Set.range ((smallInclusion X U).f n) := by
  classical
  let := simplexMetric n
  let V : ι → Set (delta n) := fun i => (simplexMap σ) ⁻¹' interior (U i)
  have hopen (i : ι) : IsOpen (V i) :=
    isOpen_interior.preimage (simplexMap σ).hom.continuous
  have hc : (⋃ i, V i) = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact hcover ((simplexMap σ) t)
  obtain ⟨ε, hε, hLeb⟩ := CompactSpace.lebesgue_number_lemma V hopen hc
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg n) (ratio_lt_one n)
  have he : ∀ᶠ k : ℕ in Filter.atTop, ratio n ^ k < ε :=
    ht.eventually (eventually_lt_nhds hε)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp he
  refine ⟨K, fun k hk => ?_⟩
  apply (small_support_iff X U n _).mpr
  intro τ hτ
  rw [singularSubdivisionPower_generator] at hτ
  let f : (chains (vertexSet (delta n))).X n ⟶
      (chains (TopCat.toSSet.obj X)).X n :=
    (SSet.chainComplexMap (affineSingularMap n) coefficient).f n ≫
      (SSet.chainComplexMap (TopCat.toSSet.map (simplexMap σ)) coefficient).f n
  obtain ⟨v, hv, htv⟩ := coefficient_map_source f
    ((affineSubdivisionPower n k).f n (affineGenerator (identityVertices n))) τ hτ
  let w : (TopCat.toSSet.obj X) _⦋n⦌ := (TopCat.toSSet.map (simplexMap σ)).app _
    ((affineSingularMap n).app _ v)
  have hw : f (generator (vertexSet (delta n)) v) =
      generator (TopCat.toSSet.obj X) w := by
    change (SSet.chainComplexMap (TopCat.toSSet.map (simplexMap σ)) coefficient).f n
      ((SSet.chainComplexMap (affineSingularMap n) coefficient).f n
        (generator (vertexSet (delta n)) v)) = _
    rw [map_generator, map_generator]
  rw [hw, coordinates_generator] at htv
  have hτw : τ = w := by
    by_contra hn
    exact htv (Finsupp.single_eq_of_ne hn)
  subst τ
  have hdiam : Metric.diam (Set.range (interpolate v)) ≤ ε :=
    (standard_iterated_image_mesh n k v hv).trans (hK k hk).le
  obtain ⟨i, hi⟩ := hLeb (Set.range (interpolate v))
    ⟨interpolate v StdSimplex.barycenter, Set.mem_range_self _⟩ hdiam
  refine ⟨i, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact interior_subset (hi (Set.mem_range_self t))

lemma chain_eventually_small {ι : Type} (X : TopCat.{0}) (U : ι → Set X)
    (hcover : ∀ x : X, ∃ i, x ∈ interior (U i)) (n : ℕ) (c : (absolute X).X n) :
    ∃ K : ℕ, ∀ k ≥ K, (singularSubdivisionPower X k).f n c ∈
      Set.range ((smallInclusion X U).f n) := by
  classical
  let threshold (σ : (TopCat.toSSet.obj X) _⦋n⦌) : ℕ :=
    (simplex_eventually_small X U hcover σ).choose
  have hthreshold (σ : (TopCat.toSSet.obj X) _⦋n⦌) (k : ℕ) (hk : k ≥ threshold σ) :=
    (simplex_eventually_small X U hcover σ).choose_spec k hk
  let s := ((coordinates (TopCat.toSSet.obj X) n).hom c).support
  refine ⟨s.sup threshold, fun k hk => ?_⟩
  rw [chain_eq_sum_generators (TopCat.toSSet.obj X) n c, map_sum]
  change _ ∈ LinearMap.range ((smallInclusion X U).f n).hom
  apply Submodule.sum_mem
  intro σ hσ
  rw [map_smul]
  apply Submodule.smul_mem
  exact hthreshold σ k ((Finset.le_sup (f := threshold) hσ).trans hk)

end WP.Topology.RationalSubdivision
