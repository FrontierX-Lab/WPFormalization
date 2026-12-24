import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFiniteAddressCorrespondence

/-! The literal ordinary pairings in the decoded strict tree use exactly
the original matched sides, with the original incoming side reindexed to zero. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Null" => ActualOriginNullFanCell S i
local notation "Side" => ActualOriginQuotientDirectedSide S i

private abbrev finiteAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  OrbitSurface.area Γ univ ≠ ⊤

private abbrev genusZeroAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2)

local notation "FiniteArea" => finiteAreaProp S
local notation "GenusZeroArea" => genusZeroAreaProp S

private theorem original_far_side_is_incoming
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) (s : Side)
    (hs : ActualOriginReducedSide S i s) :
    let G := actualOriginReducedQuotientGraph S i hf h
    let q := actualOriginQuotientSideMate S i hf s
    G.dist (.inr root) s.1 < G.dist (.inr root) q.1 →
      q.2 = actualOriginDecodedIncomingSide S i hn hf hArea h root q.1 := by
  intro G q hFar
  let R : Cell := .inr root
  let D := {s : Side // ActualOriginReducedSide S i s}
  let m := actualOriginReducedSideMate S i hf h
  let d : D := ⟨s,hs⟩
  have hm : (m d).val = q := rfl
  have hInv : Function.Involutive m := actual_origin_reduced_side_mate_involutive S i hf h
  have hAQ : ActualOriginReducedSide S i q := hm ▸ (m d).property
  obtain ⟨hTree,hNo,hU⟩ := actual_origin_reduced_quotient_is_tree S i hn hf hArea h
  have hAdj : G.Adj s.1 q.1 := ⟨hNo d,d,rfl,rfl⟩
  have hNe : R ≠ q.1 := by
    intro e
    change G.dist R s.1 < G.dist R q.1 at hFar
    rw [←e,SimpleGraph.dist_self] at hFar
    omega
  rcases hOwner : q.1 with t | t
  · let k := actualOriginParentSide S i hn hf hArea h root t
    let e : D := ⟨(.inl t,k),trivial⟩
    have hE : G.Adj (.inl t) (m e).val.1 := ⟨hNo e,e,rfl,rfl⟩
    have hCloser : G.dist R (m e).val.1 < G.dist R (.inl t) :=
      (actual_origin_parent_side_children_dist S i hn hf hArea h root t).1
    have he₁ : G.Adj q.1 (m e).val.1 := by rw [hOwner]; exact hE
    have he₂ : G.dist R (m e).val.1 < G.dist R q.1 := by rw [hOwner]; exact hCloser
    have hSource : (m e).val.1 = s.1 :=
      (paired_side_tree_unique_parent hTree R q.1 hNe).unique
        ⟨he₁,he₂⟩ ⟨hAdj.symm,hFar⟩
    have hTarget : e.val.1 = (m d).val.1 := hOwner.symm
    have hBack : (m e).val.1 = (m (m d)).val.1 := by rw [hInv]; exact hSource
    have hEq : e = m d := hU (Prod.ext hTarget hBack)
    have hSide : k = q.2 := congrArg (fun x : D => x.val.2) hEq
    exact hSide.symm
  · have hp : ActualOriginReducedSide S i ((.inr t : Cell),q.2) := by
      rw [←hOwner]
      exact hAQ
    have hSide : q.2 = 0 := hp
    exact hSide

set_option maxHeartbeats 1400000 in
-- The complete dependent address carrier is matched to the original directed side data.
/-- Each actual oriented finite BC edge reads its original pair of solid
side indices, and it remains a reduced ordinary pair in the original graph. -/
theorem actual_origin_decoded_adjacent_sides
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    let t := actualOriginDecodedStrictFiniteTree S i hn hf hArea h root
    let E := actualOriginDecodedVertexEquiv S i hn hf hArea h root
    let k := actualOriginDecodedIncomingSide S i hn hf hArea h root
    ∀ (v w : Vertex (.inl t.val)) (j l : Fin 3), AdjacentSides (.inl t.val) v j w l →
      let s : Side := (E v,k (E v)+j)
      ActualOriginReducedSide S i s ∧
        actualOriginQuotientSideMate S i hf s = (E w,k (E w)+l) := by
  intro t E k v w j l hAdj s
  let R : Cell := .inr root
  let G := actualOriginReducedQuotientGraph S i hf h
  let c : Code := .inl t.val
  let q := actualOriginQuotientSideMate S i hf s
  let A := actualOriginRootedPhysicalAddress S i hn hf hArea h root
  have hAddr (x : Vertex c) (p : List Bool) (hp : x.val = some p) : A p = some (E x) := by
    have hp' : ValidAddress c p := by
      have hX := x.property
      rw [hp] at hX
      exact hX
    have he : addressVertex c p hp' = x := Subtype.ext hp.symm
    rw [←he]
    exact actual_origin_decoded_vertex_equiv_address S i hn hf hArea h root p hp'
  obtain ⟨hl,p,hw,hr | hchild⟩ := hAdj
  · obtain ⟨hp,hv,hj⟩ := hr
    subst p
    have hV : E v = R := by
      have hv' : v = rootVertex c := Subtype.ext hv
      rw [hv']
      exact actual_origin_decoded_vertex_equiv_root S i hn hf hArea h root
    have hW := hAddr w [] hw
    have hS : s = (R,0) := by
      change (E v,k (E v)+j) = (R,0)
      rw [hV,hj,add_zero]
      rfl
    have hRed : ActualOriginReducedSide S i s := by rw [hS]; rfl
    have hQ : q.1 = E w := by
      have hHead : A [] = some (actualOriginQuotientSideMate S i hf (R,0)).1 := rfl
      rw [←hS] at hHead
      exact Option.some.inj (hHead.symm.trans hW)
    let D := {u : Side // ActualOriginReducedSide S i u}
    let e : D := ⟨s,hRed⟩
    have hT := actual_origin_reduced_quotient_is_tree S i hn hf hArea h
    have hNe : s.1 ≠ q.1 := hT.2.1 e
    have hR : s.1 = R := congrArg Prod.fst hS
    have hFar : G.dist R s.1 < G.dist R q.1 := by
      rw [hR,SimpleGraph.dist_self]
      exact Nat.pos_of_ne_zero (fun he => hNe (hR.trans
        (hT.1.connected.dist_eq_zero_iff.mp he)))
    have hSide : q.2 = k q.1 :=
      original_far_side_is_incoming S i hn hf hArea h root s hRed hFar
    refine ⟨hRed,Prod.ext hQ ?_⟩
    rw [hl,add_zero,←hQ]
    exact hSide
  · obtain ⟨p₀,b,hp,hv,hj⟩ := hchild
    subst p
    have hV := hAddr v p₀ hv
    have hW := hAddr w (p₀++[b]) hw
    have hStep := actual_origin_rooted_physical_address_append S i hn hf hArea h root p₀ b
    change A (p₀++[b]) = (A p₀).bind _ at hStep
    rw [hV,hW] at hStep
    have hVW : actualOriginRootedPhysicalStep S i hn hf hArea h root b (E v) = some (E w) :=
      hStep.symm
    rcases hOwner : E v with t | t
    · have hS : s = ((.inl t : Cell),actualOriginParentSide S i hn hf hArea h root t + j) := by
        change (E v,k (E v)+j) = _
        rw [hOwner]
        rfl
      have hRed : ActualOriginReducedSide S i s := by rw [hS]; trivial
      have hQ : q.1 = E w := by
        rw [hOwner] at hVW
        rcases b with _ | _
        · change some (actualOriginPositiveNeighbor S i hf h t (k (.inl t)+1)) =
            some (E w) at hVW
          have hJ : j = 1 := hj
          rw [hJ] at hS
          rw [show q = actualOriginQuotientSideMate S i hf s from rfl,hS]
          exact Option.some.inj hVW
        · change some (actualOriginPositiveNeighbor S i hf h t (k (.inl t)+2)) =
            some (E w) at hVW
          have hJ : j = 2 := hj
          rw [hJ] at hS
          rw [show q = actualOriginQuotientSideMate S i hf s from rfl,hS]
          exact Option.some.inj hVW
      have hD₁ := actual_origin_rooted_address_distance S i hn hf hArea h root p₀ (E v) hV
      have hD₂ := actual_origin_rooted_address_distance S i hn hf hArea h root (p₀++[b]) (E w) hW
      simp only [List.length_append,List.length_singleton] at hD₂
      have hFar : G.dist R s.1 < G.dist R q.1 := by
        rw [show s.1 = E v from rfl,hQ]
        change G.dist R (E v) = _ at hD₁
        change G.dist R (E w) = _ at hD₂
        omega
      have hSide : q.2 = k q.1 :=
        original_far_side_is_incoming S i hn hf hArea h root s hRed hFar
      refine ⟨hRed,Prod.ext hQ ?_⟩
      rw [hl,add_zero,←hQ]
      exact hSide
    · rw [hOwner] at hVW
      change none = some (E w) at hVW
      contradiction

end WP.V5.Brownian.BC
