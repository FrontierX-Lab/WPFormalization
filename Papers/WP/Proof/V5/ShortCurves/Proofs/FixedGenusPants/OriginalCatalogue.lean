import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.LeafRestriction
import Papers.WP.Proof.V5.ShortCurves.Proofs.FixedGenusPants.StarTypes
import Papers.WP.Proof.V5.ShortCurves.Definitions
import Mathlib.Data.Fintype.CardEmbedding

/-! The ORIGINAL all-genus, unoriented one-edge HT count, its literal finite
catalogue and exact falling-factorial tuples. No H.planarSide convention at
genus zero, moment premise, infinite-card zero convention or new count law. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
universe u v w z
namespace WP.V5.Stage1.HTMoments
open WP.External WP.RandomGeometry WP.Critical WP.V5.Task2.ShortCurves MeasureTheory
open scoped Classical ENNReal

theorem isomorphism_pants_leaf {n r : ℕ} {D E : MulticurveCutData n r}
    (I : D.Isomorphism E) (e : Fin r) (c : Fin D.components)
    (hc : PantsLeafData D e c) : PantsLeafData E e (I.vertexEquiv c) := by
  have hcusps := I.cuspSet_vertices {c}
  have hint := I.internalEdges_vertices {c}
  have hcross := I.crossingEdges_vertices {c}
  simp only [MulticurveCutData.Isomorphism.vertices, Finset.map_singleton] at hcusps hint hcross
  refine ⟨(I.genus_eq c).trans hc.genus_zero, ?_, ?_, ?_⟩
  · exact (congrArg Finset.card hcusps).trans hc.two_cusps
  · exact hint.trans hc.no_internal
  · exact hcross.trans hc.crossing

/-- A genuine one-edge pants leaf is exactly an actual planar side with
two original cusp labels; this works even when the parent genus is zero. -/
theorem one_edge_leaf_planar (g n : ℕ) (D : MulticurveCutData n 1)
    (hconn : D.ConnectedWithin Finset.univ)
    (heuler : (∑ c, D.genus c) + 1 + 1 = g + D.components)
    (c : Fin D.components) (hc : PantsLeafData D 0 c) :
    ∃ S : Finset (Fin n), D.PlanarSide 0 S ∧ S.card = 2 := by
  let leaf : Fin 1 → Fin D.components := fun _ => c
  have hleaf : ∀ e, PantsLeafData D e (leaf e) := by
    intro e
    have he : e = 0 := Subsingleton.elim _ _
    subst e
    exact hc
  let f := pantsCutLabels D leaf hleaf
  let I := pantsCutStarIso D leaf hleaf hconn 0 g heuler
  let S := (pantsCutGraph g n 1 f).cuspSet {(0 : Fin 1).succ}
  exact ⟨S, (I.planarSide 0 S).mp (pantsStar_planarSide g n 1 f 0),
    (pantsStar_leafData g n 1 f 0).two_cusps⟩

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n : ℕ}

theorem original_pants_iff_one_edge_leaf {X : G.Moduli g n (fun _ => 0)}
    (γ : H.Primitive g n X) :
    hasPlanarCuspSide T γ 2 ↔
      ∃ o : T.Orbit g n 1, T.orbitMem o X (fun _ => γ) ∧
        ∃ c : Fin (T.cut o).components, PantsLeafData (T.cut o) 0 c := by
  constructor
  · rintro ⟨o, ho, S, hS, hcard⟩
    obtain ⟨c, hc⟩ := planar_two_cusp_leaf (T.cut o) (T.cut_stable o) 0 S hS hcard
    exact ⟨o, ho, c, hc⟩
  · rintro ⟨o, ho, c, hc⟩
    obtain ⟨S, hS, hcard⟩ := one_edge_leaf_planar g n (T.cut o)
      (T.cut_connected o) (T.cut_euler o) c hc
    exact ⟨o, ho, S, hS, hcard⟩

theorem original_pants_simple {X : G.Moduli g n (fun _ => 0)}
    (γ : H.Primitive g n X) (hγ : hasPlanarCuspSide T γ 2) : H.simple γ := by
  obtain ⟨o, ho, _⟩ := hγ
  exact T.orbit_simple o X (fun _ => γ) ho 0

def originalShortPants (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    Finset (H.Primitive g n X) :=
  (H.shortPrimitive X L).filter (fun γ => hasPlanarCuspSide T γ 2)

@[simp] theorem mem_originalShortPants (X : G.Moduli g n (fun _ => 0)) (L : ℝ)
    (γ : H.Primitive g n X) :
    γ ∈ originalShortPants T X L ↔ H.length γ ≤ L ∧ hasPlanarCuspSide T γ 2 := by
  simp only [originalShortPants, Finset.mem_filter, H.mem_shortPrimitive]

theorem original_planarCuspCount_card (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    planarCuspCount T X 2 L = (originalShortPants T X L).card := by
  unfold planarCuspCount
  let e : {γ : H.Primitive g n X // hasPlanarCuspSide T γ 2 ∧ H.length γ ≤ L} ≃
      {γ : H.Primitive g n X // γ ∈ originalShortPants T X L} :=
    Equiv.subtypeEquivRight (fun γ => and_comm.trans (mem_originalShortPants T X L γ).symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

def OriginalPantsTuple (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (r : ℕ) :=
  {γ : Fin r → H.Primitive g n X // Function.Injective γ ∧
    ∀ i, γ i ∈ originalShortPants T X L}

def originalTupleEmbedding (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (r : ℕ) :
    OriginalPantsTuple T X L r ≃ (Fin r ↪ {γ // γ ∈ originalShortPants T X L}) where
  toFun t := ⟨fun i => ⟨t.val i, t.property.2 i⟩,
    fun _ _ h => t.property.1 (congrArg Subtype.val h)⟩
  invFun t := ⟨fun i => (t i).val,
    (fun _ _ h => t.injective (Subtype.ext h)), fun i => (t i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance originalPantsTupleFintype (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (r : ℕ) :
    Fintype (OriginalPantsTuple T X L r) :=
  Fintype.ofEquiv (Fin r ↪ {γ // γ ∈ originalShortPants T X L})
    (originalTupleEmbedding T X L r).symm

theorem original_pants_tuple_card (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (r : ℕ) :
    Nat.card (OriginalPantsTuple T X L r) = (planarCuspCount T X 2 L).descFactorial r := by
  rw [Nat.card_congr (originalTupleEmbedding T X L r), Nat.card_eq_fintype_card,
    Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, ← original_planarCuspCount_card T]

theorem original_pants_tuple_tsum_one (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (r : ℕ) :
    (∑' _ : OriginalPantsTuple T X L r, (1 : ℝ≥0∞)) =
      ((planarCuspCount T X 2 L).descFactorial r : ℝ≥0∞) := by
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [← Nat.card_eq_fintype_card, original_pants_tuple_card T]

end WP.V5.Stage1.HTMoments
