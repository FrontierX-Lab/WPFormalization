import Papers.WP.Proof.Local.CuspLabels.Axial
import Papers.WP.Proof.Local.CyclicCosets.UniqueVertex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.CuspLabels
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CutTree WP.V5.Local.CommonVertex WP.V5.Local.FN
variable (Gamma : SurfaceGroup) {m : ℕ} (cut : Fin m → PSLAxis Gamma)
  (hs : IsSimpleCut Gamma cut) (p : Deck Gamma) (hp : IsPrimitiveDeck Gamma p) (hn : ¬IsAxial (p : PSL2))
include hs hp hn

lemma primitive_nonaxial_not_fix_edge (c d : Vertex Gamma cut)
    (hadj : (dualGraph Gamma cut).Adj c d)
    (hc : p ∈ componentStabilizer Gamma cut c) (hd : p ∈ componentStabilizer Gamma cut d) : False := by
  obtain ⟨_,_,_,hEdge,_⟩ := CutTree.Classical.dual_cut_tree Gamma cut hs
  obtain ⟨i,g,hEq⟩ := hEdge c d hadj
  have hpE : p ∈ edgeStabilizer Gamma cut c d := ⟨hc,hd⟩
  rw [hEq] at hpE
  let b := g*(cut i).deck*g⁻¹
  have hpZ : (p : PSL2) ∈ Subgroup.zpowers (b : PSL2) := by
    obtain ⟨n,he⟩ := Subgroup.mem_zpowers_iff.mp hpE
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,congrArg (fun a : Deck Gamma => (a : PSL2)) he⟩
  have hpP : IsPrimitiveIn Gamma.val.group (p : PSL2) :=
    (WP.V5.Local.RootClosed.native_primitive_iff_psl Gamma p).mp hp
  have hbAx : IsAxial (b : PSL2) := isAxial_conjugate (axis_isAxial (cut i)) (g : PSL2)
  rcases WP.V5.RootedHolonomy.primitive_eq_generator_or_inverse _ b.property hpP hpZ with he | he
  · apply hn
    rw [he]
    exact hbAx
  · apply hn
    rw [he]
    exact isAxial_inv hbAx

lemma primitive_nonaxial_vertex_unique (c d : Vertex Gamma cut)
    (hc : p ∈ componentStabilizer Gamma cut c) (hd : p ∈ componentStabilizer Gamma cut d) : c = d := by
  by_contra hne
  obtain ⟨hT,hAdj,_,_,_⟩ := CutTree.Classical.dual_cut_tree Gamma cut hs
  obtain ⟨z,hcz,hFixed⟩ := first_neighbor_fixed _ hT c d hne
  have hpz := hFixed (actionGraphIso _ _ p hAdj) hc hd
  exact primitive_nonaxial_not_fix_edge Gamma cut hs p hp hn c z hcz hc hpz

/- The actual vertex CHOICE uses only the already PROVED Std3 parabolic
existence theorem. Its definition does not depend on admitted tree geometry. -/
omit hs in
def nonaxialVertex : Vertex Gamma cut :=
  (WP.V5.Local.ParabolicCut.nonaxial_fixes_component Gamma cut p hp.1 hn).choose

omit hs in
lemma nonaxialVertex_fixed : p ∈ componentStabilizer Gamma cut (nonaxialVertex Gamma cut p hp hn) :=
  (WP.V5.Local.ParabolicCut.nonaxial_fixes_component Gamma cut p hp.1 hn).choose_spec

lemma nonaxialVertex_eq_of_fixed (c : Vertex Gamma cut) (hc : p ∈ componentStabilizer Gamma cut c) :
    nonaxialVertex Gamma cut p hp hn = c :=
  primitive_nonaxial_vertex_unique Gamma cut hs p hp hn _ c (nonaxialVertex_fixed Gamma cut p hp hn) hc

end WP.V5.Local.CuspLabels
