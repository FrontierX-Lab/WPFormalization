import Papers.WP.Proof.Local.RootClosed.Cyclic

/-! Noncyclic actual component stabilizers have no extra normalizer cosets.
The argument uses the same actual tree and cyclic actual edge stabilizers. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.RootClosed
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CommonVertex

theorem noncyclic_component_normalizer_eq (Gamma : SurfaceGroup) {r : ℕ}
    (cut : Fin r → PSLAxis Gamma) (hs : IsSimpleCut Gamma cut) (c : Vertex Gamma cut)
    (hn : ¬IsCyclic (componentStabilizer Gamma cut c)) :
    Subgroup.normalizer (componentStabilizer Gamma cut c) = componentStabilizer Gamma cut c := by
  apply le_antisymm ?_ Subgroup.le_normalizer
  intro g hg
  change componentAction Gamma cut g c = c
  by_contra hne
  obtain ⟨hT,hAdj,hInv,hEdge,hWalls⟩ := CutTree.Classical.dual_cut_tree Gamma cut hs
  have hOther (b : Deck Gamma) (hb : b ∈ componentStabilizer Gamma cut c) :
      componentAction Gamma cut b (componentAction Gamma cut g c) = componentAction Gamma cut g c := by
    have hbc : (g⁻¹*b*g) • c = c := (Subgroup.mem_normalizer_iff''.mp hg b).mp hb
    change b • (g • c) = g • c
    calc
      _ = g • ((g⁻¹*b*g) • c) := by simp only [mul_smul,smul_inv_smul]
      _ = g • c := congrArg (fun v : Vertex Gamma cut => g • v) hbc
  obtain ⟨z,hcz,hFixed⟩ := first_neighbor_fixed (dualGraph Gamma cut) hT c
    (componentAction Gamma cut g c) (Ne.symm hne)
  have hle : componentStabilizer Gamma cut c ≤ edgeStabilizer Gamma cut c z := by
    intro b hb
    exact ⟨hb,hFixed (actionGraphIso Gamma cut b hAdj) hb (hOther b hb)⟩
  obtain ⟨i,k,hEq⟩ := hEdge c z hcz
  have hcyc : componentStabilizer Gamma cut c ≤ Subgroup.zpowers (k*(cut i).deck*k⁻¹) := by
    rwa [← hEq]
  exact hn (Subgroup.isCyclic_of_le hcyc)

end WP.V5.Local.RootClosed
