import Papers.WP.Proof.RandomGeometry.GeneralPlanarSingleCurveMoments

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical Topology ENNReal
universe u v w z
namespace WP.V5.Stage1.SinglePlanar
open Set Filter MeasureTheory WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ}

/-- ALL physical lengths for ONE planar curve. Literal planarSide already
implies simple, and pairwise-disjointness on Fin1 is vacuous. No collar
geometry, small-length or extra simplicity hypothesis is required. -/
theorem single_planar_partition_surjective (hg : 1≤g)
    (X : G.Moduli g n (fun _ => 0)) (k : Fin 1 → ℕ) (L : ℝ) :
    Function.Surjective (generalPlanarShortTupleToActual T hg X k L) := by
  intro gamma
  have hlength : ∀ i, H.length (gamma.val i)≤L :=
    fun i => ((H.mem_shortPlanar X (k i) L (gamma.val i)).1 (gamma.property.2 i)).1
  have hsimple : ∀ i, H.simple (gamma.val i) := by
    intro i
    obtain ⟨S,hS,_⟩ := ((H.mem_shortPlanar X (k i) L (gamma.val i)).1 (gamma.property.2 i)).2
    exact H.planar_simple (gamma.val i) S hS
  have hdisjoint : ∀ i j, i≠j → T.disjoint (gamma.val i) (gamma.val j) := by
    intro i j hne
    exact False.elim (hne (Subsingleton.elim i j))
  obtain ⟨o,ho,_⟩ := T.orbit_partition X gamma.val gamma.property.1 hsimple hdisjoint
  have htype : ∀ i, ∃ S : Finset (Fin n), (T.cut o).PlanarSide i S ∧ S.card=k i := by
    intro i
    obtain ⟨S,hS,hcard⟩ := ((H.mem_shortPlanar X (k i) L (gamma.val i)).1 (gamma.property.2 i)).2
    exact ⟨S,(T.planarSide_iff o X gamma.val ho hg i S).1 hS,hcard⟩
  exact ⟨⟨⟨o,htype⟩,gamma.val,ho,hlength⟩,Subtype.ext rfl⟩

def singlePlanarPartitionEquiv (hg : 1≤g) (X : G.Moduli g n (fun _ => 0))
    (k : Fin 1 → ℕ) (L : ℝ) :
    GeneralPlanarShortTuple T X k L ≃ OrderedGeneralPlanarTuple (H:=H) X k L :=
  Equiv.ofBijective (generalPlanarShortTupleToActual T hg X k L)
    ⟨generalPlanarShortTupleToActual_injective T hg X k L,single_planar_partition_surjective T hg X k L⟩

/-- Exact actual single-curve orbit unfolding at ALL lengths, for any
nonnegative length test supported below the physical cutoff. -/
theorem single_planar_weighted_orbit_sum (hg : 1≤g)
    (X : G.Moduli g n (fun _ => 0)) (k : Fin 1 → ℕ) (L : ℝ)
    (F : (Fin 1 → ℝ) → ℝ≥0∞) (hsupport : ∀ x, ¬(∀ i, x i≤L) → F x=0) :
    (∑' o : GeneralPlanarOrbit T g n 1 k, T.orbitSum o.val F X)=
      generalPlanarTupleWindowSum (H:=H) X k L F := by
  simp_rw [generalPlanarOrbitShort_weighted_sum T _ X L F hsupport]
  rw [←ENNReal.tsum_sigma]
  have he := (singlePlanarPartitionEquiv T hg X k L).tsum_eq
    (fun gamma => F (fun i => H.length (gamma.val i)))
  change (∑' p : GeneralPlanarShortTuple T X k L, F (fun i => H.length (p.2.val i)))=_
  convert he using 1
  · exact tsum_congr (fun _ => rfl)
  · rfl

/-- Every actual one-edge planar configuration is the original star, now
without the old collar cutoff. This does not extend the r>=2 assertion. -/
theorem single_planar_actual_star_sum (hg : 1≤g)
    (X : G.Moduli g n (fun _ => 0)) (k : Fin 1 → ℕ) (L : ℝ)
    (F : (Fin 1 → ℝ) → ℝ≥0∞) (hsupport : ∀ x, ¬(∀ i, x i≤L) → F x=0) :
    generalPlanarTupleWindowSum (H:=H) X k L F=generalPlanarStarWindowSum T g n 1 k F X := by
  rw [←single_planar_weighted_orbit_sum T hg X k L F hsupport,
    generalPlanarOrbit_sum_decomposition T X k F,generalPlanar_single_remainder_zero H T hg,add_zero]

/-- Exact original H.planarCount, including all possible cusp counts and
every physical length cutoff, equals the actual ordinary star orbit sum. -/
theorem single_planar_count_eq_star (hg : 1≤g) (X : G.Moduli g n (fun _ => 0)) (k : ℕ) (L : ℝ) :
    (H.planarCount X k L : ℝ≥0∞)=
      generalPlanarStarWindowSum T g n 1 (fun _ => k) (pantsWindowTest (fun _ => Icc 0 L)) X := by
  rw [←generalPlanar_single_count_eq_planarCount H X k L,
    ←generalPlanarTupleWindowSum_test_eq_count H X (fun _ : Fin 1 => k) L (fun _ => Icc 0 L)]
  exact single_planar_actual_star_sum T hg X _ L _ (pantsWindowTest_support _ L (fun _ => Subset.rfl))

end WP.V5.Stage1.SinglePlanar
