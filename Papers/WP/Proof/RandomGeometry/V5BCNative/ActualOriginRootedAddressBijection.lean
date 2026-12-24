import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRootedPhysicalAddresses

/-! The actual original cyclic left and right child choices give
one address per original nonroot cell. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

private def followAddress {V : Type*} (step : Bool → V → Option V) (seed : V)
    (path : List Bool) : Option V :=
  path.foldl (fun u b => u.bind (step b)) (some seed)

private theorem followAddress_append {V : Type*} (step : Bool → V → Option V) (seed : V)
    (path : List Bool) (b : Bool) :
    followAddress step seed (path ++ [b]) = (followAddress step seed path).bind (step b) := by
  simp only [followAddress,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem followAddress_length {V : Type*} (step : Bool → V → Option V) (seed : V)
    (depth : V → ℕ)
    (hStep : ∀ {b u v}, step b u = some v → depth v = depth u + 1)
    (p : List Bool) (v : V) (h : followAddress step seed p = some v) :
    depth v = depth seed + p.length := by
  induction p using List.reverseRecOn generalizing v with
  | nil =>
    change some seed = some v at h
    rw [←Option.some.inj h,List.length_nil,add_zero]
  | append_singleton p b ih =>
    rw [followAddress_append] at h
    cases hp : followAddress step seed p with
    | none => rw [hp] at h; contradiction
    | some u =>
      rw [hp] at h
      have hNext : step b u = some v := h
      rw [hStep hNext,ih u hp,List.length_append,List.length_singleton,add_assoc]

private theorem followAddress_inj {V : Type*} (step : Bool → V → Option V) (seed : V)
    (depth : V → ℕ)
    (hStep : ∀ {b u v}, step b u = some v → depth v = depth u + 1)
    (hPair : ∀ {a b u v w}, step a u = some w → step b v = some w → u = v ∧ a = b)
    (p q : List Bool) (v : V)
    (hp : followAddress step seed p = some v) (hq : followAddress step seed q = some v) :
    p = q := by
  have hLength := (followAddress_length step seed depth hStep p v hp).symm.trans
    (followAddress_length step seed depth hStep q v hq)
  have hL : p.length = q.length := Nat.add_left_cancel hLength
  clear hLength
  induction p using List.reverseRecOn generalizing q v with
  | nil => exact (List.length_eq_zero_iff.mp hL.symm).symm
  | append_singleton p a ih =>
    cases q using List.reverseRecOn with
    | nil => simp at hL
    | append_singleton q b =>
      rw [followAddress_append] at hp hq
      cases hpa : followAddress step seed p with
      | none => rw [hpa] at hp; contradiction
      | some u =>
        cases hqa : followAddress step seed q with
        | none => rw [hqa] at hq; contradiction
        | some w =>
          rw [hpa] at hp
          rw [hqa] at hq
          have hNextA : step a u = some v := hp
          have hNextB : step b w = some v := hq
          obtain ⟨rfl,rfl⟩ := hPair hNextA hNextB
          simp only [List.length_append,List.length_singleton,Nat.add_right_cancel_iff] at hL
          rw [ih q u hpa hqa hL]

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "Cell" => ActualOriginQuotientFanCell S i

private abbrev finiteAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  OrbitSurface.area Γ univ ≠ (⊤ : ℝ≥0∞)

private abbrev genusZeroAreaProp : Prop :=
  let _ := S.discrete
  let _ := S.free
  (OrbitSurface.area Γ univ).toReal = 2 * Real.pi * ((n : ℝ) - 2)

local notation "FiniteArea" => finiteAreaProp S
local notation "GenusZeroArea" => genusZeroAreaProp S

private theorem head_ne_root
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i) :
    actualOriginRootedHeadCell S i hf h root ≠ (.inr root : Cell) := by
  let D := {s : ActualOriginQuotientDirectedSide S i // ActualOriginReducedSide S i s}
  let d : D := ⟨((.inr root : Cell),0),rfl⟩
  let m := actualOriginReducedSideMate S i hf h
  obtain ⟨_,hNo,_⟩ := actual_origin_reduced_quotient_is_tree S i hn hf hArea h
  have hEdge : (.inr root : Cell) ≠ (m d).val.1 := hNo d
  exact Ne.symm hEdge

private theorem rooted_step_adj_dist
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i) :
    let gr := actualOriginReducedQuotientGraph S i hf h
    let st := actualOriginRootedPhysicalStep S i hn hf hArea h root
    ∀ {u v : Cell} {b : Bool}, st b u = some v →
      gr.Adj u v ∧ gr.dist (.inr root : Cell) v = gr.dist (.inr root : Cell) u+1 := by
  intro gr st u v b he
  rcases u with t | t
  · let k := actualOriginParentSide S i hn hf hArea h root t
    let j := if b then k+2 else k+1
    let D := {s : ActualOriginQuotientDirectedSide S i // ActualOriginReducedSide S i s}
    let d : D := ⟨(.inl t,j),trivial⟩
    change some (actualOriginPositiveNeighbor S i hf h t j) = some v at he
    have hv := Option.some.inj he
    obtain ⟨_,hNo,_⟩ := actual_origin_reduced_quotient_is_tree S i hn hf hArea h
    have hE : gr.Adj (.inl t) (actualOriginPositiveNeighbor S i hf h t j) :=
      ⟨hNo d,d,rfl,rfl⟩
    refine ⟨hv ▸ hE,?_⟩
    rw [←hv]
    have hDist := (actual_origin_parent_side_children_dist S i hn hf hArea h root t).2
    cases b
    · exact hDist.1
    · exact hDist.2
  · change none = some v at he
    contradiction

private theorem rooted_step_dir_eq
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i) :
    let st := actualOriginRootedPhysicalStep S i hn hf hArea h root
    ∀ {u v : Cell} {a b : Bool}, st a u = some v → st b u = some v → a = b := by
  intro st u v a b ha hb
  rcases u with t | t
  · let k := actualOriginParentSide S i hn hf hArea h root t
    let D := {s : ActualOriginQuotientDirectedSide S i // ActualOriginReducedSide S i s}
    let d (c : Bool) : D := ⟨(.inl t,if c then k+2 else k+1),trivial⟩
    let m := actualOriginReducedSideMate S i hf h
    change some (m (d a)).val.1 = some v at ha
    change some (m (d b)).val.1 = some v at hb
    have ha' := Option.some.inj ha
    have hb' := Option.some.inj hb
    obtain ⟨_,_,hI⟩ := actual_origin_reduced_quotient_is_tree S i hn hf hArea h
    have he : d a = d b := hI (Prod.ext rfl (ha'.trans hb'.symm))
    have hk := congrArg (fun p : D => p.val.2) he
    cases a <;> cases b
    · rfl
    · change k+1 = k+2 at hk
      exact ((show (1 : Fin 3) ≠ 2 by decide) (add_left_cancel hk)).elim
    · change k+2 = k+1 at hk
      exact ((show (2 : Fin 3) ≠ 1 by decide) (add_left_cancel hk)).elim
    · rfl
  · change none = some v at ha
    contradiction

private theorem head_distance_pos
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i) :
    let gr := actualOriginReducedQuotientGraph S i hf h
    0 < gr.dist (.inr root : Cell) (actualOriginRootedHeadCell S i hf h root) := by
  intro gr
  obtain ⟨hT,_,_⟩ := actual_origin_reduced_quotient_is_tree S i hn hf hArea h
  have hNear := head_ne_root S i hn hf hArea h root
  exact Nat.pos_of_ne_zero fun he =>
    hNear (hT.connected.dist_eq_zero_iff.mp he).symm

private theorem rooted_step_same_parent
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i) :
    let st := actualOriginRootedPhysicalStep S i hn hf hArea h root
    ∀ {u v w : Cell} {a b : Bool}, st a u = some w → st b v = some w →
      u = v ∧ a = b := by
  intro st u v w a b ha hb
  obtain ⟨had,hd⟩ := rooted_step_adj_dist S i hn hf hArea h root ha
  obtain ⟨hbd,hd'⟩ := rooted_step_adj_dist S i hn hf hArea h root hb
  obtain ⟨hT,_,_⟩ := actual_origin_reduced_quotient_is_tree S i hn hf hArea h
  have hW : (.inr root : Cell) ≠ w := by
    intro he
    rw [←he,SimpleGraph.dist_self] at hd
    omega
  have hu : u = v := (paired_side_tree_unique_parent hT (.inr root : Cell) w hW).unique
    ⟨had.symm,by omega⟩ ⟨hbd.symm,by omega⟩
  subst v
  exact ⟨rfl,rooted_step_dir_eq S i hn hf hArea h root ha hb⟩

/-- The actual distance of a valid physical address increases by one per
edge from the original head cell. -/
theorem actual_origin_rooted_address_distance
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i)
    (p : List Bool) (v : Cell) :
    let gr := actualOriginReducedQuotientGraph S i hf h
    let a := actualOriginRootedPhysicalAddress S i hn hf hArea h root
    a p = some v → gr.dist (.inr root : Cell) v =
      gr.dist (.inr root : Cell) (actualOriginRootedHeadCell S i hf h root) + p.length := by
  intro gr a he
  exact followAddress_length (actualOriginRootedPhysicalStep S i hn hf hArea h root)
    (actualOriginRootedHeadCell S i hf h root) (gr.dist (.inr root : Cell))
    (fun he => (rooted_step_adj_dist S i hn hf hArea h root he).2) p v he

/-- Two valid original rooted addresses agree if they reach the same
physical cell. The proof peels the unique actual parent at every step. -/
theorem actual_origin_rooted_address_injective
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i)
    (p q : List Bool) (v : Cell) :
    let a := actualOriginRootedPhysicalAddress S i hn hf hArea h root
    a p = some v → a q = some v → p = q := by
  intro a hp hq
  let gr := actualOriginReducedQuotientGraph S i hf h
  exact followAddress_inj (actualOriginRootedPhysicalStep S i hn hf hArea h root)
    (actualOriginRootedHeadCell S i hf h root) (gr.dist (.inr root : Cell))
    (fun he => (rooted_step_adj_dist S i hn hf hArea h root he).2)
    (fun ha hb => rooted_step_same_parent S i hn hf hArea h root ha hb) p q v hp hq

/-- The original finite addresses provide exactly one representative of
each nonroot cell and no representative of the retained root. -/
theorem actual_origin_rooted_address_exists_unique
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : ActualOriginNullFanCell S i) (v : Cell) :
    let a := actualOriginRootedPhysicalAddress S i hn hf hArea h root
    (∃! p : List Bool, a p = some v) ↔ v ≠ (.inr root : Cell) := by
  intro a
  constructor
  · rintro ⟨p,hp,_⟩ rfl
    have hd := actual_origin_rooted_address_distance S i hn hf hArea h root p (.inr root : Cell) hp
    have hHead := head_distance_pos S i hn hf hArea h root
    rw [SimpleGraph.dist_self] at hd
    omega
  · intro hv
    obtain ⟨p,hp⟩ :=
      actual_origin_rooted_physical_address_surjective_away_root S i hn hf hArea h root v hv
    exact ⟨p,hp,fun q hq =>
      actual_origin_rooted_address_injective S i hn hf hArea h root q p v hq hp⟩

end WP.V5.Brownian.BC
