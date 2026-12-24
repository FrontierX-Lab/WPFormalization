import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingletonTreeRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingletonCutCollapse
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CutTreeWeightCollapse

/-! Base the original physical single-waist word on any vertex of a
finer actual cut, retaining the same holonomy up to a single conjugation. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource

variable {R : CofiniteSurfaceGroup} {m : ℕ} (A : Fin m → PSLAxis R.val) (i : Fin m)
  (D : CutSides (A i))

local notation "B" => (fun _ : Fin 1 => A i)
local notation "T" => (dualGraph R.val A)
local notation "U" => (dualGraph R.val B)
local notation "V" => (Vertex R.val A)
local notation "C" => (original_singleton_cut_collapse R.val A i)
local notation "H" => (actualSingleCutComponentEquiv R.val (A i))

/-- Pull the physical weight back to the same actual fine dual tree. -/
def original_fine_retwist_weight (rho : Representation R) (Q : SL(2,ℝ)) (t : ℝ)
    (x y : V) : PSL2 :=
  original_singleton_physical_weight (A i) D rho Q t (C x) (C y)

/-- A collapsed original wall carries no physical twist. -/
theorem original_fine_retwist_weight_of_collapsed
    (hA : IsSimpleCut R.val A) (rho : Representation R) (Q : SL(2,ℝ))
    (hQ : NormalizesImageAxis rho (A i).deck Q) (t : ℝ) {x y : V} (h : C x = C y) :
    original_fine_retwist_weight A i D rho Q t x y = 1 := by
  have hW := original_singleton_physical_weight_properties (A i) D (hA.1 i) rho Q hQ t
  unfold original_fine_retwist_weight
  rw [h]
  exact hW.1 _

/-- The fine weights retain exact deck equivariance and inverse crossing
orientation, including all contracted original edges. -/
theorem original_fine_retwist_weight_properties
    (hA : IsSimpleCut R.val A) (rho : Representation R) (Q : SL(2,ℝ))
    (hQ : NormalizesImageAxis rho (A i).deck Q) (t : ℝ) :
    let w := original_fine_retwist_weight A i D rho Q t
    (∀ x y, w y x = (w x y)⁻¹) ∧
    (∀ d : Deck R.val, ∀ x y, w (d • x) (d • y) = rho.hom d*w x y*(rho.hom d)⁻¹) ∧
    ∀ x y, C x = H D.left → C y = H D.right → w x y = physicalAxisTranslation Q t := by
  obtain ⟨_,hInv,hCov,hK⟩ := original_singleton_physical_weight_properties (A i) D (hA.1 i) rho Q hQ t
  refine ⟨fun x y => hInv (C x) (C y),fun d x y => ?_,fun x y hx hy => ?_⟩
  · unfold original_fine_retwist_weight
    simp only [original_singleton_cut_collapse_equivariant]
    exact hCov d (C x) (C y)
  · unfold original_fine_retwist_weight
    rwa [hx,hy]

/-- The marked holonomy on the genuine fine graph is computed with the
original physical weights and their genuine deck transports. -/
def original_fine_retwist_deck (hA : IsSimpleCut R.val A)
    (rho : Representation R) (Q : SL(2,ℝ)) (hQ : NormalizesImageAxis rho (A i).deck Q)
    (t : ℝ) (o : V) : Deck R.val →* PSL2 := by
  have hW := original_singleton_physical_weight_properties (A i) D (hA.1 i) rho Q hQ t
  have hInv := hW.2.1
  have hCov := hW.2.2.1
  refine treeRetwistDeck (native_dualGraph_isTree R.val A hA)
    (fun d x y => (native_dualGraph_adj_equivariant R.val A d x y).mpr)
    rho.hom (original_fine_retwist_weight A i D rho Q t)
    (fun x y _ => hInv (C x) (C y)) ?_ o
  intro d x y _
  unfold original_fine_retwist_weight
  simp only [original_singleton_cut_collapse_equivariant]
  exact hCov d (C x) (C y)

/-- Read the fine holonomy on an arbitrary deck word. -/
theorem original_fine_retwist_deck_eval (hA : IsSimpleCut R.val A)
    (rho : Representation R) (Q : SL(2,ℝ)) (hQ : NormalizesImageAxis rho (A i).deck Q)
    (t : ℝ) (o : V) (d : Deck R.val) :
    original_fine_retwist_deck A i D hA rho Q hQ t o d =
      treePathProduct (native_dualGraph_isTree R.val A hA) (original_fine_retwist_weight A i D rho Q t)
        o (d • o) * rho.hom d := rfl

/-- The deck transport of a fine chamber is the frame used to conjugate
any marked primitive of a different, untouched wall. -/
theorem original_fine_retwist_deck_vertex_transport (hA : IsSimpleCut R.val A)
    (rho : Representation R) (Q : SL(2,ℝ)) (hQ : NormalizesImageAxis rho (A i).deck Q)
    (t : ℝ) (o v : V) (d : Deck R.val) :
    let q := treePathProduct (native_dualGraph_isTree R.val A hA) (original_fine_retwist_weight A i D rho Q t) o
    original_fine_retwist_deck A i D hA rho Q hQ t o d * q v = q (d • v)*rho.hom d := by
  unfold original_fine_retwist_deck
  apply treeRetwistDeck_vertex_transport

/-- The fine transport and the literal original physical relation give
conjugate holonomy on every original marked deck word. -/
theorem original_fine_retwist_reads_raw_physical_twist (hA : IsSimpleCut R.val A)
    (rho sigma : Representation R) (Q : SL(2,ℝ)) (t : ℝ)
    (hQ : NormalizesImageAxis rho (A i).deck Q)
    (hTw : (SeparatingPresentation.{0} D ∧ SeparatingTwistRelation D rho sigma Q t) ∨
      (∃ S : NonseparatingSides D, NonseparatingPresentation.{0} S ∧ NonseparatingTwistRelation S rho sigma Q t))
    (o : V) :
    ∃ c : PSL2, ∀ d : Deck R.val,
      original_fine_retwist_deck A i D hA rho Q hQ t o d = c*sigma.hom d*c⁻¹ := by
  obtain ⟨hU,hAdj,hAct,_,_,_,_⟩ := actual_single_cuff_tree_readout R.val (A i) D (hA.1 i)
  obtain ⟨_,hSigma⟩ := original_singleton_tree_reads_raw_physical_twist (A i) D (hA.1 i) rho sigma Q t hTw
  let w := original_singleton_physical_weight (A i) D rho Q t
  obtain ⟨hDiag,hInv,hCov,_⟩ := original_singleton_physical_weight_properties (A i) D (hA.1 i) rho Q hQ t
  let hI (x y : Vertex R.val B) (_ : (U).Adj x y) := hInv x y
  let hC (d : Deck R.val) (x y : Vertex R.val B) (_ : (U).Adj x y) := hCov d x y
  let q := treePathProduct hU w
  refine ⟨q (C o) (H D.left),fun d => ?_⟩
  have he := treeRetwistDeck_change_base hU hAct rho.hom w hI hC (C o) (H D.left) d
  change q (C o) (d • C o)*rho.hom d =
    q (C o) (H D.left)*(q (H D.left) (d • (H D.left))*rho.hom d)*(q (C o) (H D.left))⁻¹ at he
  rw [←hSigma d] at he
  rw [original_fine_retwist_deck_eval]
  unfold original_fine_retwist_weight
  rw [treePathProduct_of_contracted_edges (native_dualGraph_isTree R.val A hA) hU C
    (original_singleton_cut_collapse_edge R.val A i hA) w hDiag hI,
    original_singleton_cut_collapse_equivariant]
  exact he

#print axioms original_fine_retwist_weight_of_collapsed
#print axioms original_fine_retwist_weight_properties
#print axioms original_fine_retwist_deck_eval
#print axioms original_fine_retwist_deck_vertex_transport
#print axioms original_fine_retwist_reads_raw_physical_twist

end WP.V5.BoundaryRelabelProposal
