import Papers.WP.Proof.RandomGeometry.V5Dense.MovingCapData
import Papers.WP.Proof.RandomGeometry.V5Dense.ActualRootedCutCode
import Papers.WP.Proof.Spectral.Supercritical.RootLeafIsolation.Combinatorial

/-! Simultaneous physical cuts for a moving band of planar waists. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseGeometry
open WP WP.External
open WP.RandomGeometry WP.RandomGeometry.PlanarCut WP.V5.DenseAllrCutCode
open WP.V5.DenseCapCount WP.V5.Stage1.RootLeafIsolation
universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
    {H : HyperbolicCurveGeometry.{u, v, w} G}

/-- Every selected cap has at least half the moving scale in its mass factor. -/
private theorem moving_side_bound (K L : ℕ → ℝ) {g n : ℕ} (hK : 4 ≤ K g)
    (X : G.Moduli g n (fun _ => 0)) (q : H.Primitive g n X)
    (hq : q ∈ movingCaps K L (H := H) X) :
    ∃ S : Finset (Fin n), H.planarSide q = some S ∧ H.length q ≤ L g ∧
      K g / 2 ≤ (S.card : ℝ) - 1 := by
  classical
  obtain ⟨j, hj, hc⟩ := Finset.mem_biUnion.mp hq
  obtain ⟨hL, S, hS, hcard⟩ := (H.mem_shortPlanar X (j + 2) (L g) q).mp hc
  refine ⟨S, hS, hL, ?_⟩
  have hfloor : ⌊K g⌋₊ ≤ S.card := hcard.symm ▸ (Finset.mem_filter.mp hj).2.1
  have hcast : (⌊K g⌋₊ : ℝ) ≤ S.card := by exact_mod_cast hfloor
  linarith only [hK, hcast, Nat.lt_floor_add_one (K g)]

/-- The entire selected family admits one cut, with one leaf for each actual cap. -/
theorem moving_caps_actual_star (T : MulticurveTopology.{u, v, w, z} G H)
    (C : CollarGeometry G H T) (K L : ℕ → ℝ) {g n : ℕ} (hg : 1 ≤ g)
    (hK : 4 ≤ K g) (hshort : L g < 2 * Real.arsinh 1)
    (X : G.Moduli g n (fun _ => 0))
    (hpair : (movingNestedPairs K L (H := H) X).card = 0) :
    let r := (movingCaps K L (H := H) X).card
    ∃ (γ : Fin r → H.Primitive g n X) (o : T.Orbit g n r)
      (root : Fin (T.cut o).components) (U : Fin r → Finset (Fin (T.cut o).components)),
      T.orbitMem o X γ ∧ (T.cut o).genus root = g ∧
      ∀ i, H.length (γ i) ≤ L g ∧ (T.cut o).IsSide i (U i) ∧
        (T.cut o).SideGenus (U i) 0 ∧
        H.planarSide (γ i) = some ((T.cut o).cuspSet (U i)) ∧
        K g / 2 ≤ (((T.cut o).cuspSet (U i)).card : ℝ) - 1 ∧
        U i = {childEnd (T.cut o) U i} := by
  classical
  let F := movingCaps K L (H := H) X
  let e := (Finset.equivFin F).symm
  let γ := fun i => (e i).val
  have hinj : Function.Injective γ := fun _ _ h => e.injective (Subtype.ext h)
  choose S hS hlen hmass using fun i =>
    moving_side_bound K L hK X (γ i) (e i).property
  have hs (i) := H.planar_simple (γ i) _ (hS i)
  obtain ⟨o, ho, _⟩ := T.orbit_partition X γ hinj hs (fun i j hij =>
    C.shortSimple_disjoint _ _ (hinj.ne hij) (hs i) (hs j)
      ((hlen i).trans_lt hshort) ((hlen j).trans_lt hshort))
  have hside (i) : (T.cut o).PlanarSide i (S i) :=
    (T.planarSide_iff o X γ ho hg i _).mp (hS i)
  let U := fun i => (hside i).choose
  have hU (i) := (hside i).choose_spec
  let O : GeneralPlanarOrbit T g n _ (fun i => (S i).card) :=
    ⟨o, fun i => ⟨S i, hside i, rfl⟩⟩
  let root := actualGenusRoot T hg O
  have hroot : (T.cut o).genus root = g := (actualGenusRoot_spec T hg O).1
  have hnot (i) : root ∉ U i := by
    intro h
    have hz := planar_side_genus_zero _ (T.cut_connected o)
      (fun j => ⟨U j, (hU j).1⟩) i (U i) (hU i).1 (hU i).2.1 root h
    exact (Nat.ne_of_gt hg) (hroot.symm.trans hz)
  have hnested (i j) (hij : S i ⊂ S j) : False := by
    have hm : (γ j, γ i) ∈ movingNestedPairs K L (H := H) X :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(e j).property, (e i).property⟩,
        S j, S i, hS j, hS i, hij⟩
    exact (Finset.card_pos.mpr ⟨_, hm⟩).ne' hpair
  refine ⟨γ, o, root, U, ho, hroot, ?_⟩
  intro i
  have hleaf := isolated_root_leaf_of_no_nested_cusp_side (T.cut o)
    (T.cut_connected o) U (fun j => (hU j).1) (fun j => (hU j).2.1)
    (T.cut_stable o) root hnot i (fun j _ h => by
      rw [(hU i).2.2, (hU j).2.2] at h
      exact h.elim (hnested j i) (hnested i j))
  refine ⟨hlen i, (hU i).1, (hU i).2.1, ?_, ?_, hleaf.1⟩
  · rw [(hU i).2.2]
    exact hS i
  · rw [(hU i).2.2]
    exact hmass i

end WP.V5.DenseGeometry
