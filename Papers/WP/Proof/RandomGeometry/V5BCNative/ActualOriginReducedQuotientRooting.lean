import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginReducedQuotientDegrees
import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideTreeRooting

/-! Rooting at the original retained cusp leaves two actual cyclically
ordered child sides at each positive physical cell. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group

/-- A side at the original positive cell goes to its literal physical mate. -/
def actualOriginPositiveNeighbor
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (h : ActualOriginGenericLabelledGeometry S)
    (t : ActualOriginPositiveFanCell S i) (k : Fin 3) : ActualOriginQuotientFanCell S i :=
  (actualOriginReducedSideMate S i hf h ⟨(.inl t,k),trivial⟩).val.1

/-- For each original positive cell there is a unique parent side. Its
next two cyclic sides are the actual plane-ordered children. -/
theorem actual_origin_positive_has_ordered_children
    (hn : 3 ≤ n)
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area Γ univ ≠ ⊤)
    (hArea : let _ := S.discrete
             let _ := S.free
             (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2))
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i)
    (t : ActualOriginPositiveFanCell S i) :
    let G := actualOriginReducedQuotientGraph S i hf h
    let r : ActualOriginQuotientFanCell S i := .inr root
    let v : ActualOriginQuotientFanCell S i := .inl t
    let q := actualOriginPositiveNeighbor S i hf h t
    ∃! k : Fin 3, G.dist r (q k) < G.dist r v ∧
      G.dist r (q (k+1)) = G.dist r v + 1 ∧ G.dist r (q (k+2)) = G.dist r v + 1 := by
  intro G r v q
  let D := {s : ActualOriginQuotientDirectedSide S i // ActualOriginReducedSide S i s}
  let m := actualOriginReducedSideMate S i hf h
  let d (k : Fin 3) : D := ⟨(.inl t,k),trivial⟩
  obtain ⟨hTree,hNo,hUnique⟩ := actual_origin_reduced_quotient_is_tree S i hn hf hArea h
  have hr : r ≠ v := Sum.inr_ne_inl
  have hEdge (k : Fin 3) : G.Adj v (q k) :=
    ⟨hNo (d k),d k,rfl,rfl⟩
  have hq : Function.Injective q := by
    intro j k he
    have hd : d j = d k := hUnique (Prod.ext rfl he)
    exact congrArg (fun x : D => x.val.2) hd
  have hP := paired_side_tree_unique_parent hTree r v hr
  obtain ⟨p,hp⟩ := hP.exists
  have hpE : v ≠ p ∧ ∃ s : D, s.val.1 = v ∧ (m s).val.1 = p := hp.1
  obtain ⟨_,s,hs,hm⟩ := hpE
  let k := s.val.2
  have he : s = d k := Subtype.ext (Prod.ext hs rfl)
  have hqK : q k = p := by
    change (m (d k)).val.1 = p
    exact (congrArg (fun x : D => (m x).val.1) he.symm).trans hm
  have hOne : k+1 ≠ k := by
    intro hh
    exact (show (1 : Fin 3) ≠ 0 by decide) (add_left_cancel (hh.trans (add_zero k).symm))
  have hTwo : k+2 ≠ k := by
    intro hh
    exact (show (2 : Fin 3) ≠ 0 by decide) (add_left_cancel (hh.trans (add_zero k).symm))
  have hFar (j : Fin 3) (hj : j ≠ k) : G.dist r (q j) = G.dist r v + 1 := by
    refine paired_side_tree_dist_add_one_of_adj_ne_parent hTree r v p (q j) hr hp (hEdge j) ?_
    intro hJ
    exact hj (hq (hJ.trans hqK.symm))
  have hNear : G.dist r (q k) < G.dist r v := by simpa only [hqK] using hp.2
  refine ⟨k,⟨hNear,hFar (k+1) hOne,hFar (k+2) hTwo⟩,?_⟩
  rintro l ⟨hl,_,_⟩
  exact hq (hP.unique ⟨hEdge l,hl⟩ ⟨hEdge k,hNear⟩)

end WP.V5.Brownian.BC
