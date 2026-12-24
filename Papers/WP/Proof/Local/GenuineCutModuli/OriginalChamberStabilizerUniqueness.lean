import Papers.WP.Proof.Local.CutTree.NativeDualTree
import Papers.WP.Proof.Geometry.CofiniteDeckNoncyclic
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalRelativeChamberMarking

/-! An original noncyclic chamber stabilizer fixes exactly one vertex
of the genuine cut tree. This identifies a relative deck return directly
from the actual reglued deck words. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

variable (Γ : SurfaceGroup) {r : ℕ} (a : Fin r → PSLAxis Γ) (hS : IsSimpleCut Γ a)

local notation "V" => Vertex Γ a
local notation "H" v:max => componentStabilizer Γ a v

include hS in
/-- If the noncyclic original stabilizer of a chamber also fixed a
different chamber, it would fix the first edge of the unique tree path. -/
theorem original_noncyclic_stabilizer_fixes_unique_chamber (v w : V)
    (hNoncyc : ¬IsCyclic (H v)) (hFix : H v ≤ H w) : v = w := by
  classical
  by_contra hne
  let G := dualGraph Γ a
  let hTree := native_dualGraph_isTree Γ a hS
  obtain ⟨p,hp⟩ := (hTree.existsUnique_path v w).exists
  have hLen : 0 < p.length := by
    by_contra h
    have hz : p.length = 0 := Nat.eq_zero_of_not_pos h
    exact hne (SimpleGraph.Walk.exists_length_eq_zero_iff.mp ⟨p,hz⟩)
  let z := p.getVert 1
  have hAdj : G.Adj v z := by
    simpa only [SimpleGraph.Walk.getVert_zero] using p.adj_getVert_succ (i := 0) hLen
  have hEdge : H v ≤ edgeStabilizer Γ a v z := by
    intro b hb
    refine ⟨hb,(mem_componentStabilizer_iff Γ a z b).mpr ?_⟩
    have hv : b • v = v := (mem_componentStabilizer_iff Γ a v b).mp hb
    have hw : b • w = w := (mem_componentStabilizer_iff Γ a w b).mp (hFix hb)
    let F : G →g G := ⟨fun x => b • x,fun {x y} h =>
      (native_dualGraph_adj_equivariant Γ a b x y).mpr h⟩
    let q := (p.map F).copy hv hw
    have hq : q.IsPath := by
      have hMap : (p.map F).IsPath := hp.map (MulAction.injective b)
      exact (SimpleGraph.Walk.isPath_copy _ hv hw).mpr hMap
    have he := (hTree.existsUnique_path v w).unique hq hp
    have h := congrArg (fun t : G.Walk v w => t.getVert 1) he
    simp only [q,SimpleGraph.Walk.getVert_copy,SimpleGraph.Walk.getVert_map] at h
    exact h
  obtain ⟨i,b,hCyc⟩ := native_edge_stabilizer_primitive Γ a hS v z hAdj
  have hLe : H v ≤ Subgroup.zpowers (b*(a i).deck*b⁻¹) := hCyc ▸ hEdge
  let e := Subgroup.inclusion hLe
  exact hNoncyc (isCyclic_of_injective e (Subgroup.inclusion_injective hLe))

/-- The actual based deck chart identifies this chamber stabilizer with
the deck of the original complete finite-area reference. -/
theorem original_marked_chamber_stabilizer_noncyclic
    (v : V) (R : CofiniteSurfaceGroup) (J : Deck R.val ≃* H v) : ¬IsCyclic (H v) := by
  intro h
  exact deck_not_isCyclic_of_finite_area R.val R.property.2 (J.isCyclic.mpr h)

include hS in
/-- The exact chamber return of an ambient marking is determined by its
original reglued deck words when the child stabilizer is noncyclic. -/
theorem original_chamber_return_of_reglued_words
    (v : V) (hNoncyc : ¬IsCyclic (H v))
    (f : MulAut (Deck Γ)) (E : V ≃ V)
    (hE : ∀ (b : Deck Γ) (x : V), E (b • x) = f b • E x)
    (d : Deck Γ) (M : MulAut (H v))
    (hWords : ∀ b : H v, f b.val = d * (M b).val * d⁻¹) :
    E v = d • v := by
  have hFix : H v ≤ H (d⁻¹ • E v) := by
    intro b hb
    let z : H v := ⟨b,hb⟩
    obtain ⟨u,hu⟩ := M.surjective z
    have hWord : f u.val = d*b*d⁻¹ := by rw [hWords,hu]
    have huFix : f u.val • E v = E v :=
      (hE u.val v).symm.trans (congrArg E ((mem_componentStabilizer_iff Γ a v u.val).mp u.property))
    have hbFix : b • (d⁻¹ • E v) = d⁻¹ • E v := by
      rw [← mul_smul,show b*d⁻¹ = d⁻¹*f u.val by rw [hWord]; group,mul_smul,huFix]
    exact (mem_componentStabilizer_iff Γ a (d⁻¹ • E v) b).mpr hbFix
  have h := original_noncyclic_stabilizer_fixes_unique_chamber Γ a hS v (d⁻¹ • E v) hNoncyc hFix
  exact (smul_inv_smul d (E v)).symm.trans (congrArg (d • ·) h.symm)

end WP.V5.Local.CutTree
