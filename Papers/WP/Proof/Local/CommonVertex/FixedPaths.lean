import Papers.WP.Proof.Local.CutTree.FixedVertexReduction

/-! Fixed-point convexity in a simplicial tree, proved from Mathlib's
uniqueness of actual finite simple paths. -/
noncomputable section
set_option autoImplicit false
universe u
namespace WP.V5.Local.CommonVertex
variable {V : Type u} (G : SimpleGraph V) (hG : G.IsTree)
include hG

theorem path_vertices_fixed (e : G ≃g G) {x y : V} (hx : e x = x) (hy : e y = y)
    (p : G.Walk x y) (hp : p.IsPath) (n : ℕ) : e (p.getVert n) = p.getVert n := by
  let q : G.Walk x y := (p.map e.toHom).copy hx hy
  have hq : q.IsPath := (SimpleGraph.Walk.isPath_copy _ hx hy).mpr
    (hp.map e.injective)
  have he : q = p := (hG.existsUnique_path x y).unique hq hp
  have hn := congrArg (fun w : G.Walk x y => w.getVert n) he
  simpa [q] using hn

/-- If two distinct endpoints are fixed, the same first edge toward the
second endpoint is fixed for EVERY graph automorphism fixing both. -/
theorem first_neighbor_fixed (x y : V) (hxy : x ≠ y) :
    ∃ z : V, G.Adj x z ∧ ∀ e : G ≃g G, e x = x → e y = y → e z = z := by
  obtain ⟨p, hp, _⟩ := hG.existsUnique_path x y
  cases p with
  | nil => exact False.elim (hxy rfl)
  | @cons x z y hxz q =>
    refine ⟨z, hxz, ?_⟩
    intro e heX heY
    simpa using path_vertices_fixed G hG e heX heY (.cons hxz q) hp 1

end WP.V5.Local.CommonVertex
