import Papers.WP.Proof.RandomGeometry.GeneralPlanarOrbitDecomposition

/-! The original planar tuple partition at arbitrary physical lengths.
Actual disjointness is retained in the finite tuple domain, so no collar
smallness is used to turn intersecting curves into cut records. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped ENNReal
universe u v w z
namespace WP.V5.DenseSimple
open WP.External WP.RandomGeometry
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H) {g n r : ℕ}

def DisjointPlanarTuple (X : G.Moduli g n (fun _ => 0))
    (k : Fin r → ℕ) (L : ℝ) :=
  {γ : OrderedGeneralPlanarTuple (H:=H) X k L //
    ∀ i j, i ≠ j → T.disjoint (γ.val i) (γ.val j)}

instance (X : G.Moduli g n (fun _ => 0)) (k : Fin r → ℕ) (L : ℝ) :
    Fintype (DisjointPlanarTuple T X k L) := by
  classical
  unfold DisjointPlanarTuple
  infer_instance

def cutTupleToDisjoint (hg : 1 ≤ g) (X : G.Moduli g n (fun _ => 0))
    (k : Fin r → ℕ) (L : ℝ) :
    GeneralPlanarShortTuple T X k L → DisjointPlanarTuple T X k L := fun p =>
  ⟨generalPlanarShortTupleToActual T hg X k L p,
    T.orbit_disjoint p.1.val X p.2.val p.2.property.1⟩

theorem cutTupleToDisjoint_bijective (hg : 1 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (k : Fin r → ℕ) (L : ℝ) :
    Function.Bijective (cutTupleToDisjoint T hg X k L) := by
  constructor
  · intro p q hpq
    exact generalPlanarShortTupleToActual_injective T hg X k L (congrArg Subtype.val hpq)
  · intro γ
    have hlength : ∀ i, H.length (γ.val.val i) ≤ L :=
      fun i => ((H.mem_shortPlanar X (k i) L _).mp (γ.val.property.2 i)).1
    have hsimple : ∀ i, H.simple (γ.val.val i) := by
      intro i
      obtain ⟨_, S, hS, _⟩ := (H.mem_shortPlanar X (k i) L _).mp (γ.val.property.2 i)
      exact H.planar_simple _ S hS
    obtain ⟨o, ho, _⟩ := T.orbit_partition X γ.val.val γ.val.property.1 hsimple γ.property
    have htype : ∀ i, ∃ S : Finset (Fin n), (T.cut o).PlanarSide i S ∧ S.card = k i := by
      intro i
      obtain ⟨_, S, hS, hcard⟩ := (H.mem_shortPlanar X (k i) L _).mp (γ.val.property.2 i)
      exact ⟨S, (T.planarSide_iff o X γ.val.val ho hg i S).mp hS, hcard⟩
    refine ⟨⟨⟨o, htype⟩, γ.val.val, ho, hlength⟩, ?_⟩
    apply Subtype.ext
    exact Subtype.ext rfl

def disjointPlanarTupleEquiv (hg : 1 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (k : Fin r → ℕ) (L : ℝ) :
    GeneralPlanarShortTuple T X k L ≃ DisjointPlanarTuple T X k L :=
  Equiv.ofBijective _ (cutTupleToDisjoint_bijective T hg X k L)

/-- Exact ordered source tuples with genuine disjointness, before any
expectation or limit. It includes nested planar configurations. -/
theorem all_length_planar_orbit_sum (hg : 1 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (k : Fin r → ℕ) (L : ℝ)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : ∀ x, ¬(∀ i, x i ≤ L) → F x = 0) :
    (∑'o : GeneralPlanarOrbit T g n r k, T.orbitSum o.val F X) =
      ∑'γ : DisjointPlanarTuple T X k L, F (fun i => H.length (γ.val.val i)) := by
  simp_rw [generalPlanarOrbitShort_weighted_sum T _ X L F hF]
  rw [←ENNReal.tsum_sigma]
  have he := (disjointPlanarTupleEquiv T hg X k L).tsum_eq
    (fun γ => F (fun i => H.length (γ.val.val i)))
  change (∑'p : GeneralPlanarShortTuple T X k L, F (fun i => H.length (p.2.val i))) = _
  convert he using 1
  apply tsum_congr
  intro p
  rfl

/-- The star/remainder split is valid on a full physical box once the
domain records actual disjointness. Neither a small-length hypothesis nor
a replacement of the source planar type is introduced. -/
theorem disjoint_star_remainder (hg : 1 ≤ g)
    (X : G.Moduli g n (fun _ => 0)) (k : Fin r → ℕ) (L : ℝ)
    (F : (Fin r → ℝ) → ℝ≥0∞) (hF : ∀ x, ¬(∀ i, x i ≤ L) → F x = 0) :
    (∑'γ : DisjointPlanarTuple T X k L, F (fun i => H.length (γ.val.val i))) =
      generalPlanarStarWindowSum T g n r k F X +
        generalPlanarRemainderWindowSum T g n r k F X := by
  rw [←all_length_planar_orbit_sum T hg X k L F hF]
  exact generalPlanarOrbit_sum_decomposition T X k F

end WP.V5.DenseSimple
