import Papers.WP.Proof.Local.CommonVertex.FixedPaths
import Mathlib.Algebra.Group.Commute.Basic

/-! Noncommuting actual deck elements cannot fix an actual cut edge and
cannot have two distinct common fixed vertices. No carrier selection is a
field and no extra tree theorem is admitted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open Set
open scoped UpperHalfPlane Classical
namespace WP.V5.Local.CommonVertex
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)

def actionGraphIso (a : Deck Gamma)
    (hadj : ∀ a x y, (dualGraph Gamma cut).Adj (componentAction Gamma cut a x)
      (componentAction Gamma cut a y) ↔ (dualGraph Gamma cut).Adj x y) :
    dualGraph Gamma cut ≃g dualGraph Gamma cut where
  toEquiv := componentAction Gamma cut a
  map_rel_iff' := by intro x y; exact hadj a x y

/-- Cyclic edge stabilizers exclude two actual noncommuting elements. -/
theorem noncommuting_not_fix_edge (hs : IsSimpleCut Gamma cut)
    (a b : Deck Gamma) (hn : ¬Commute a b) (c d : Vertex Gamma cut)
    (hcd : (dualGraph Gamma cut).Adj c d)
    (hac : componentAction Gamma cut a c = c) (had : componentAction Gamma cut a d = d)
    (hbc : componentAction Gamma cut b c = c) (hbd : componentAction Gamma cut b d = d) : False := by
  obtain ⟨_, _, _, hedge, _⟩ := Classical.dual_cut_tree Gamma cut hs
  obtain ⟨i, g, he⟩ := hedge c d hcd
  have ha : a ∈ edgeStabilizer Gamma cut c d := ⟨hac, had⟩
  have hb : b ∈ edgeStabilizer Gamma cut c d := ⟨hbc, hbd⟩
  rw [he] at ha hb
  obtain ⟨r, hr⟩ := Subgroup.mem_zpowers_iff.mp ha
  obtain ⟨s, hs⟩ := Subgroup.mem_zpowers_iff.mp hb
  apply hn
  rw [← hr, ← hs]
  exact Commute.zpow_zpow_self _ _ _

theorem noncommuting_common_vertex_unique (hs : IsSimpleCut Gamma cut)
    (a b : Deck Gamma) (hn : ¬Commute a b) (c d : Vertex Gamma cut)
    (hac : componentAction Gamma cut a c = c) (had : componentAction Gamma cut a d = d)
    (hbc : componentAction Gamma cut b c = c) (hbd : componentAction Gamma cut b d = d) : c = d := by
  by_contra hne
  obtain ⟨hTree, hAdj, _, _, _⟩ := Classical.dual_cut_tree Gamma cut hs
  obtain ⟨z, hcz, hfix⟩ := first_neighbor_fixed (dualGraph Gamma cut) hTree c d hne
  have haz : componentAction Gamma cut a z = z :=
    hfix (actionGraphIso Gamma cut a hAdj) hac had
  have hbz : componentAction Gamma cut b z = z :=
    hfix (actionGraphIso Gamma cut b hAdj) hbc hbd
  exact noncommuting_not_fix_edge Gamma cut hs a b hn c z hcz hac haz hbc hbz

/-- Existence still requires the genuine ellipticity hypotheses. Uniqueness
now follows by proof from the actual noncommuting generators and cut action. -/
theorem unique_generated_group_component (hs : IsSimpleCut Gamma cut) (B : Finset (Deck Gamma))
    (hB : ∀ a ∈ B, ∃ c : Vertex Gamma cut, componentAction Gamma cut a c = c)
    (hBB : ∀ a ∈ B, ∀ b ∈ B, ∃ c : Vertex Gamma cut,
      componentAction Gamma cut (a * b) c = c)
    (hn : ∃ a ∈ B, ∃ b ∈ B, ¬Commute a b) :
    ∃! c : Vertex Gamma cut, Subgroup.closure (B : Set (Deck Gamma)) ≤ componentStabilizer Gamma cut c := by
  obtain ⟨c, hc⟩ := generated_group_fixes_component Gamma cut hs B hB hBB
  refine ⟨c, hc, ?_⟩
  intro d hd
  obtain ⟨a, ha, b, hb, hab⟩ := hn
  exact noncommuting_common_vertex_unique Gamma cut hs a b hab d c
    (hd (Subgroup.subset_closure ha)) (hc (Subgroup.subset_closure ha))
    (hd (Subgroup.subset_closure hb)) (hc (Subgroup.subset_closure hb))

end WP.V5.Local.CommonVertex
