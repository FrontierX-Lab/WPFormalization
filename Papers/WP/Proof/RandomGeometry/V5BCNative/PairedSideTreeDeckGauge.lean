import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideTreeRooting

/-! An actual ordinary pairing tree permits a compatible choice of lifts
of its triangles. No ordinary side contributes to the resulting deck group. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Brownian.BC

private def pairedSidePotential {V H : Type*} [Group H] [DecidableEq V] (root : V)
    (parent : ∀ v : V, v ≠ root → V)
    (transition : ∀ v : V, v ≠ root → H) : ℕ → V → H
  | 0, _ => 1
  | k+1, v => if h : v = root then 1 else
      pairedSidePotential root parent transition k (parent v h) * transition v h

/-- In a tree with a single directed side in each direction along an edge,
inverse deck transitions admit a normalized compatible lift at every vertex. -/
theorem paired_side_tree_deck_gauge {V D H : Type*} [Group H] (owner : D → V) (mate : D → D)
    (hInv : Function.Involutive mate) (hNoLoop : ∀ d, owner d ≠ owner (mate d))
    (hUnique : Function.Injective fun d => (owner d, owner (mate d)))
    (hTree : (pairedSideGraph owner mate hInv).IsTree)
    (c : D → H) (hInverse : ∀ d, c (mate d) = (c d)⁻¹) (root : V) :
    ∃ g : V → H, g root = 1 ∧ ∀ d, g (owner (mate d)) = g (owner d) * c d := by
  classical
  let G := pairedSideGraph owner mate hInv
  let depth := G.dist root
  have hParent (v : V) (h : v ≠ root) :
      ∃ d : D, owner (mate d) = v ∧ depth (owner d) < depth v := by
    obtain ⟨u,hu,_⟩ := paired_side_tree_unique_parent hTree root v h.symm
    obtain ⟨_,d,hd,hd'⟩ := hu.1.symm
    refine ⟨d,hd',?_⟩
    rw [hd]
    exact hu.2
  let s (v : V) (h : v ≠ root) : D := (hParent v h).choose
  let p (v : V) (h : v ≠ root) : V := owner (s v h)
  let q (v : V) (h : v ≠ root) : H := c (s v h)
  let g (v : V) := pairedSidePotential root p q (depth v) v
  refine ⟨g,?_,?_⟩
  · have hz : depth root = 0 := SimpleGraph.dist_self
    simp only [g,hz,pairedSidePotential]
  have hForward (d : D) (hDepth : depth (owner (mate d)) = depth (owner d)+1) :
      g (owner (mate d)) = g (owner d) * c d := by
    let u := owner d
    let v := owner (mate d)
    change depth v = depth u+1 at hDepth
    have hD : depth u < depth v := by omega
    have hNe : v ≠ root := by
      intro hv
      change depth u < depth v at hD
      rw [hv] at hD
      have hZero : depth root = 0 := SimpleGraph.dist_self
      omega
    have hSource : owner (s v hNe) = u := by
      have h1 : G.Adj v (owner (s v hNe)) := by
        have hEdge : G.Adj (owner (s v hNe)) (owner (mate (s v hNe))) :=
          ⟨hNoLoop _,s v hNe,rfl,rfl⟩
        rw [(hParent v hNe).choose_spec.1] at hEdge
        exact hEdge.symm
      have h2 : G.Adj v u := (show G.Adj u v from ⟨hNoLoop d,d,rfl,rfl⟩).symm
      exact (paired_side_tree_unique_parent hTree root v hNe.symm).unique
        ⟨h1,(hParent v hNe).choose_spec.2⟩ ⟨h2,hD⟩
    have hEq : s v hNe = d :=
      hUnique (Prod.ext hSource (hParent v hNe).choose_spec.1)
    change pairedSidePotential root p q (depth v) v = g u * c d
    rw [hDepth,pairedSidePotential,dite_eq_right hNe]
    change pairedSidePotential root p q (depth u) (owner (s v hNe)) * c (s v hNe) =
      g u * c d
    rw [hEq]
  intro d
  have hAdj : G.Adj (owner d) (owner (mate d)) := ⟨hNoLoop d,d,rfl,rfl⟩
  rcases hTree.dist_eq_dist_add_one_of_adj root hAdj with hf | hb
  · have hBack : depth (owner (mate (mate d))) = depth (owner (mate d))+1 := by
      rw [hInv]
      exact hf
    have he := hForward (mate d) hBack
    rw [hInv,hInverse] at he
    calc
      g (owner (mate d)) = (g (owner (mate d)) * (c d)⁻¹) * c d := by
        rw [mul_assoc,inv_mul_cancel,mul_one]
      _ = g (owner d) * c d := by rw [←he]
  · change depth (owner (mate d)) = depth (owner d)+1 at hb
    exact hForward d hb

end WP.V5.Brownian.BC
