import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRootedPhysicalTree

/-! Each vertex of the original physical tree other than the old-root
cusp is reached by the original ordered child steps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ENNReal MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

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

/-- One true left or right adjacency, in the cyclic order fixed by the
actual incoming side. Traversal terminates at a retained cusp. -/
def actualOriginRootedPhysicalStep (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (r : ActualOriginNullFanCell S i) (b : Bool) :
    Cell → Option Cell
  | .inr _ => none
  | .inl t =>
    let k := actualOriginParentSide S i hn hf hArea h r t
    some (actualOriginPositiveNeighbor S i hf h t (if b then k+2 else k+1))

/-- Follow a finite ordered address from the first original physical cell. -/
def actualOriginRootedPhysicalAddress (hn : 3 ≤ n) (hf : FiniteArea)
    (hArea : GenusZeroArea) (h : ActualOriginGenericLabelledGeometry S)
    (r : ActualOriginNullFanCell S i) (p : List Bool) : Option Cell :=
  p.foldl (fun v b => v.bind (actualOriginRootedPhysicalStep S i hn hf hArea h r b))
    (some (actualOriginRootedHeadCell S i hf h r))

/-- Appending one letter follows the indicated original child side. -/
theorem actual_origin_rooted_physical_address_append (hn : 3 ≤ n) (hf : FiniteArea)
    (hArea : GenusZeroArea) (h : ActualOriginGenericLabelledGeometry S)
    (r : ActualOriginNullFanCell S i) (p : List Bool) (b : Bool) :
    actualOriginRootedPhysicalAddress S i hn hf hArea h r (p++[b]) =
      (actualOriginRootedPhysicalAddress S i hn hf hArea h r p).bind
        (actualOriginRootedPhysicalStep S i hn hf hArea h r b) := by
  simp only [actualOriginRootedPhysicalAddress,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem actual_origin_retained_has_unique_neighbor
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (r : ActualOriginNullFanCell S i) :
    let G := actualOriginReducedQuotientGraph S i hf h
    let head := actualOriginRootedHeadCell S i hf h r
    G.Adj (.inr r) head ∧ ∀ v, G.Adj (.inr r) v → v = head := by
  intro G head
  let R : Cell := .inr r
  let D := {s : ActualOriginQuotientDirectedSide S i // ActualOriginReducedSide S i s}
  let d : D := ⟨(R,0),rfl⟩
  let m := actualOriginReducedSideMate S i hf h
  have hNo := (actual_origin_reduced_quotient_is_tree S i hn hf hArea h).2.1 d
  refine ⟨⟨hNo,d,rfl,rfl⟩,?_⟩
  intro v hv
  change R ≠ v ∧ ∃ s : D, s.val.1 = R ∧ (m s).val.1 = v at hv
  obtain ⟨_,⟨⟨u,k⟩,hk⟩,he,hm⟩ := hv
  change u = R at he
  subst u
  have hk₀ : k = 0 := hk
  subst k
  exact hm.symm

private theorem actual_origin_fin3_eq_succ_or_succ_succ (j k : Fin 3) (h : j ≠ k) :
    j = k+1 ∨ j = k+2 := by
  fin_cases j <;> fin_cases k <;> first | (left; rfl) | (right; rfl) | contradiction

/-- Every original nonroot cell has a literal physical address. -/
theorem actual_origin_rooted_physical_address_surjective_away_root
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (r : ActualOriginNullFanCell S i)
    (y : Cell) (hy : y ≠ .inr r) :
    ∃ p, actualOriginRootedPhysicalAddress S i hn hf hArea h r p = some y := by
  let G := actualOriginReducedQuotientGraph S i hf h
  let R : Cell := .inr r
  let head := actualOriginRootedHeadCell S i hf h r
  let A := actualOriginRootedPhysicalAddress S i hn hf hArea h r
  let D := {s : ActualOriginQuotientDirectedSide S i // ActualOriginReducedSide S i s}
  let m := actualOriginReducedSideMate S i hf h
  obtain ⟨hTree,hNo,_⟩ := actual_origin_reduced_quotient_is_tree S i hn hf hArea h
  have hSound (k : ℕ) :
      ∀ v : Cell, G.dist R v = k → v ≠ R → ∃ p, A p = some v := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hD hv
      obtain ⟨u,hu,_⟩ := paired_side_tree_unique_parent hTree R v hv.symm
      by_cases he : u = R
      · have hAdj : G.Adj R v := he ▸ hu.1.symm
        have hHead := (actual_origin_retained_has_unique_neighbor S i hn hf hArea h r).2 v hAdj
        exact ⟨[],congrArg some hHead.symm⟩
      · have hLess : G.dist R u < k := hD ▸ hu.2
        obtain ⟨p,hp⟩ := ih (G.dist R u) hLess u rfl he
        rcases u with t | t
        · have hEdge : Sum.inl t ≠ v ∧ ∃ s : D, s.val.1 = Sum.inl t ∧ (m s).val.1 = v :=
            hu.1.symm
          obtain ⟨_,s,hs,hm⟩ := hEdge
          let l := s.val.2
          let k₀ := actualOriginParentSide S i hn hf hArea h r t
          let q := actualOriginPositiveNeighbor S i hf h t
          let d : D := ⟨(.inl t,l),trivial⟩
          have hsd : s = d := Subtype.ext (Prod.ext hs rfl)
          have hq : q l = v := (congrArg (fun x : D => (m x).val.1) hsd.symm).trans hm
          have hne : l ≠ k₀ := by
            intro hh
            have hNear := (actual_origin_parent_side_children_dist S i hn hf hArea h r t).1
            change G.dist R (q k₀) < G.dist R (.inl t) at hNear
            rw [←hh,hq] at hNear
            exact (lt_asymm hu.2) hNear
          rcases actual_origin_fin3_eq_succ_or_succ_succ l k₀ hne with hl | hr
          · refine ⟨p++[false],?_⟩
            change actualOriginRootedPhysicalAddress S i hn hf hArea h r (p++[false]) = some v
            rw [actual_origin_rooted_physical_address_append]
            change (A p).bind (actualOriginRootedPhysicalStep S i hn hf hArea h r false) = some v
            rw [hp]
            exact congrArg some ((congrArg q hl).symm.trans hq)
          · refine ⟨p++[true],?_⟩
            change actualOriginRootedPhysicalAddress S i hn hf hArea h r (p++[true]) = some v
            rw [actual_origin_rooted_physical_address_append]
            change (A p).bind (actualOriginRootedPhysicalStep S i hn hf hArea h r true) = some v
            rw [hp]
            exact congrArg some ((congrArg q hr).symm.trans hq)
        · obtain ⟨w,hw,_⟩ := paired_side_tree_unique_parent hTree R (.inr t) (Ne.symm he)
          have hUnique := (actual_origin_retained_has_unique_neighbor S i hn hf hArea h t).2
          have hu' := (hUnique w hw.1).trans (hUnique v hu.1.symm).symm
          rw [hu'] at hw
          exact (lt_asymm hw.2 hu.2).elim
  exact hSound (G.dist R y) y rfl hy

end WP.V5.Brownian.BC
