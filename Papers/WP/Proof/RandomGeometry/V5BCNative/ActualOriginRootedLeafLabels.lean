import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRootedStrictTree
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginRootedAddressBijection
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanDegeneration

/-! The nonroot tips of the recovered original BC tree are precisely all
actual retained cusps other than the prescribed old root. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped ENNReal UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Brownian.BC.ComponentPruning WP.V5.Brownian.BC.Geometry

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)
local notation "Cell" => ActualOriginQuotientFanCell S i
local notation "Null" => ActualOriginNullFanCell S i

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

/-- Physical addresses of the ordered leaves of a finite tree. -/
def actualOriginBinaryLeafAddresses {α : Type*} : BinaryTree α → List (List Bool)
  | .nil => [[]]
  | .node _ l root => (actualOriginBinaryLeafAddresses l).map (false :: ·) ++
      (actualOriginBinaryLeafAddresses root).map (true :: ·)

private theorem actual_origin_binary_leaf_addresses_length {α : Type*} (t : BinaryTree α) :
    (actualOriginBinaryLeafAddresses t).length = t.numLeaves := by
  induction t with
  | nil => rfl
  | node a l root hl hr =>
    simp only [actualOriginBinaryLeafAddresses,List.length_append,List.length_map,
      BinaryTree.numLeaves,hl,hr]

private theorem actual_origin_binary_leaf_addresses_nodup {α : Type*} (t : BinaryTree α) :
    (actualOriginBinaryLeafAddresses t).Nodup := by
  induction t with
  | nil => exact List.nodup_singleton _
  | node a l root hl hr =>
    apply List.Nodup.append (hl.map fun _ _ e => (List.cons.inj e).2)
      (hr.map fun _ _ e => (List.cons.inj e).2)
    intro x hx hy
    obtain ⟨u,_,hu⟩ := List.mem_map.mp hx
    obtain ⟨v,_,hv⟩ := List.mem_map.mp hy
    exact Bool.false_ne_true (List.cons.inj (hu.trans hv.symm)).1

private def physicalAddressFrom (step : Bool → Cell → Option Cell)
    (v : Cell) (p : List Bool) : Option Cell :=
  p.foldl (fun w b => w.bind (step b)) (some v)

private theorem actual_origin_leaf_address_from_iff
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) (p : List Bool) (v : Cell) :
    p ∈ actualOriginBinaryLeafAddresses
        (actualOriginRootedPhysicalBranch S i hn hf hArea h root v) ↔
      ∃ t : Null, physicalAddressFrom S i
        (actualOriginRootedPhysicalStep S i hn hf hArea h root) v p = some (.inr t) := by
  induction p generalizing v with
  | nil =>
    rcases v with t | t
    · rw [actual_origin_rooted_physical_branch_node]
      simp [actualOriginBinaryLeafAddresses,physicalAddressFrom]
    · rw [actual_origin_rooted_physical_branch_leaf]
      simp [actualOriginBinaryLeafAddresses,physicalAddressFrom]
  | cons b p ih =>
    rcases v with t | t
    · let j := actualOriginParentSide S i hn hf hArea h root t
      let q := actualOriginPositiveNeighbor S i hf h t
      rw [actual_origin_rooted_physical_branch_node]
      have hFrom :
          physicalAddressFrom S i
              (actualOriginRootedPhysicalStep S i hn hf hArea h root) (.inl t) (b :: p) =
            physicalAddressFrom S i
              (actualOriginRootedPhysicalStep S i hn hf hArea h root)
              (q (if b then j+2 else j+1)) p :=
        rfl
      rw [hFrom,←ih]
      cases b <;>
        simp [actualOriginBinaryLeafAddresses,List.mem_map,j,q]
    · rw [actual_origin_rooted_physical_branch_leaf]
      have hNone (l : List Bool) :
          l.foldl (fun (w : Option Cell) b =>
            w.bind (actualOriginRootedPhysicalStep S i hn hf hArea h root b)) none = none := by
        induction l with
        | nil => rfl
        | cons _ l ih => exact ih
      change b :: p ∈ actualOriginBinaryLeafAddresses (.nil : BinaryTree (_ × Fin 3)) ↔
        ∃ t : Null, p.foldl (fun (w : Option Cell) b =>
          w.bind (actualOriginRootedPhysicalStep S i hn hf hArea h root b)) none = some (.inr t)
      simp [actualOriginBinaryLeafAddresses,hNone]

/-- Under the actual height rule an ordered address is a leaf exactly if
it reaches an original retained cusp cell. -/
theorem actual_origin_rooted_leaf_address_iff
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) (p : List Bool) :
    p ∈ actualOriginBinaryLeafAddresses
        (actualOriginRootedPhysicalTree S i hn hf hArea h root) ↔
      ∃ t : Null, (actualOriginRootedPhysicalAddress S i hn hf hArea h root) p = some (.inr t) :=
  actual_origin_leaf_address_from_iff S i hn hf hArea h root p
    (actualOriginRootedHeadCell S i hf h root)

/-- The physically ordered leaf addresses are in bijection with the
actual retained cusp cells besides the root. -/
def actualOriginRootedLeafEquiv
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    {p : List Bool // p ∈ actualOriginBinaryLeafAddresses
      (actualOriginRootedPhysicalTree S i hn hf hArea h root)} ≃ {t : Null // t ≠ root} := by
  let addr := actualOriginRootedPhysicalAddress S i hn hf hArea h root
  let T := actualOriginRootedPhysicalTree S i hn hf hArea h root
  let D := {p : List Bool // p ∈ actualOriginBinaryLeafAddresses T}
  have hLeaf (p : D) : ∃ t : Null, addr p.val = some (.inr t) :=
    (actual_origin_rooted_leaf_address_iff S i hn hf hArea h root p.val).mp p.property
  let f (p : D) : {t : Null // t ≠ root} :=
    ⟨(hLeaf p).choose,by
      let t := (hLeaf p).choose
      have hP : addr p.val = some (.inr t) := (hLeaf p).choose_spec
      have he : ∃! q, addr q = some (.inr t) :=
        ⟨p.val,hP,fun q hq =>
          actual_origin_rooted_address_injective S i hn hf hArea h root q p.val (.inr t) hq hP⟩
      have hNe := (actual_origin_rooted_address_exists_unique S i hn hf hArea h root (.inr t)).mp he
      exact fun hr => hNe (congrArg Sum.inr hr)⟩
  have hf' (p : D) : addr p.val = some (.inr (f p).val) := (hLeaf p).choose_spec
  apply Equiv.ofBijective f
  constructor
  · intro p q he
    apply Subtype.ext
    have hEq := congrArg Subtype.val he
    have hq : addr q.val = some (.inr (f p).val) := hEq ▸ hf' q
    exact actual_origin_rooted_address_injective S i hn hf hArea h root p.val q.val
      (.inr (f p).val) (hf' p) hq
  · intro t
    obtain ⟨p,hP,_⟩ := (actual_origin_rooted_address_exists_unique S i hn hf hArea h root
      (.inr t.val)).mpr (fun e => t.property (Sum.inr.inj e))
    let q : D := ⟨p,(actual_origin_rooted_leaf_address_iff S i hn hf hArea h root p).mpr ⟨t.val,hP⟩⟩
    refine ⟨q,Subtype.ext ?_⟩
    exact Sum.inr.inj (Option.some.inj ((hf' q).symm.trans hP))

/-- The exact width-one condition gives one original retained triangular
cell for each true retained cusp label. -/
theorem actual_origin_null_fan_label_bijective_of_period_valences
    (h : ∀ j : {j : Fin n // j ≠ i}, actualOriginRetainedPeriodValence S i j = 1) :
    Function.Bijective (fun t : Null => t.1) := by
  let _ := S.discrete
  let _ := S.free
  let C (j : {j : Fin n // j ≠ i}) := {ab : ℝ × ℝ // AdjacentKleinFanPair
    (actualOriginNullContactAbscissas Γ P (S.atlas.scaling (S.labels j))
      (actualOriginRetainedSupportCoefficient S i j)) ab.1 ab.2 ∧ ab.1 ∈ Ico 0 1}
  have hCard (j : {j : Fin n // j ≠ i}) : Nat.card (C j) = 1 := by
    let Q := S.atlas.scaling (S.labels j)
    let p := S.atlas.generator (S.labels i)
    let f := S.atlas.generator (S.labels j)
    have hr := actual_origin_retained_support_coefficient_spec S i j
    have hm := actual_origin_null_fan_period_valence Γ P Q p f
      (atlas_generator_primitive Γ S.atlas (S.labels i))
      (atlas_generator_signed_frame Γ S.atlas (S.labels i))
      (atlas_generator_signed_frame Γ S.atlas (S.labels j)) _ hr.1 hr.2.2
    have hVal := h j
    rw [actualOriginRetainedPeriodValence] at hVal
    let E := actualOriginNullContactAbscissas Γ P Q (actualOriginRetainedSupportCoefficient S i j)
    change Nat.card ↥{ab : ℝ × ℝ | AdjacentKleinFanPair E ab.1 ab.2 ∧ ab.1 ∈ Ico 0 1} = 1
    simpa only [AdjacentKleinFanPair,and_assoc,Set.mem_ofPred_eq] using hm.trans hVal
  constructor
  · rintro ⟨j,u⟩ ⟨k,v⟩ e
    change j = k at e
    subst k
    have hSub : Subsingleton (C j) := (Nat.card_eq_one_iff_unique.mp (hCard j)).1
    exact congrArg (Sigma.mk j) (hSub.elim u v)
  · intro j
    obtain ⟨p⟩ := (Nat.card_eq_one_iff_unique.mp (hCard j)).2
    exact ⟨⟨j,p⟩,rfl⟩


/-- Generic labelled geometry gives one original null fan cell for each retained label. -/
theorem actual_origin_null_fan_label_bijective (h : ActualOriginGenericLabelledGeometry S) :
    Function.Bijective (fun t : Null => t.1) :=
  actual_origin_null_fan_label_bijective_of_period_valences S i
    (actual_origin_generic_labelled_fan_exact_valences S i h).2

/-- The depth-first physical addresses carry exactly the actual original cusp
labels left after removing the distinguished origin and the fixed root. -/
def actualOriginRootedLeafLabelEquiv
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    {p : List Bool // p ∈ actualOriginBinaryLeafAddresses
      (actualOriginRootedPhysicalTree S i hn hf hArea h root)} ≃
      {j : {j : Fin n // j ≠ i} // j ≠ root.1} := by
  let e : Null ≃ {j : Fin n // j ≠ i} :=
    Equiv.ofBijective _ (actual_origin_null_fan_label_bijective S i h)
  exact (actualOriginRootedLeafEquiv S i hn hf hArea h root).trans
    (Equiv.subtypeEquiv e fun t =>
      ⟨fun hne he => hne (e.injective he),fun hne he => hne (congrArg e he)⟩)

private theorem packAngleTree_leaves (t : AngleTree) :
    (packAngleTree t).1.numLeaves = t.numLeaves := by
  induction t with
  | nil => rfl
  | node a l root hl hr =>
    change (packAngleTree l).1.numLeaves + (packAngleTree root).1.numLeaves =
      l.numLeaves + root.numLeaves
    rw [hl,hr]

private theorem map_angle_leaves {α β : Type*} (f : α → β) (t : BinaryTree α) :
    (t.map f).numLeaves = t.numLeaves := by
  induction t with
  | nil => rfl
  | node a l root hl hr => simp only [BinaryTree.map,BinaryTree.numLeaves,hl,hr]

/-- The original recovered strict finite tree has exactly the correct
number of original nonroot cusps. -/
theorem actual_origin_decoded_strict_finite_tree_num_leaves
    (hn : 3 ≤ n) (hf : FiniteArea) (hArea : GenusZeroArea)
    (h : ActualOriginGenericLabelledGeometry S) (root : Null) :
    (actualOriginDecodedStrictFiniteTree S i hn hf hArea h root).val.1.numLeaves = n - 2 := by
  classical
  let T := actualOriginRootedPhysicalTree S i hn hf hArea h root
  let A := actualOriginRootedAngleBranch S i hn hf hArea h root
    (actualOriginRootedHeadCell S i hf h root)
  let L := actualOriginBinaryLeafAddresses T
  let C := L.toFinset
  have hLength : (actualOriginDecodedStrictFiniteTree S i hn hf hArea h root).val.1.numLeaves =
      L.length := by
    change (packAngleTree A).1.numLeaves = _
    rw [packAngleTree_leaves,actual_origin_binary_leaf_addresses_length]
    exact map_angle_leaves _ _
  rw [hLength]
  let e : {p : List Bool // p ∈ L} ≃ ↥C :=
    Equiv.subtypeEquivRight (fun p => (List.mem_toFinset : p ∈ C ↔ p ∈ L).symm)
  have hL : Nat.card {p : List Bool // p ∈ L} = L.length := by
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe,List.card_toFinset,
      List.dedup_eq_self.mpr (actual_origin_binary_leaf_addresses_nodup T)]
  have hN : Nat.card Null + 1 = n := by
    let e : Null ≃ {j : Fin n // j ≠ i} :=
      Equiv.ofBijective _ (actual_origin_null_fan_label_bijective S i h)
    rw [Nat.card_congr e,←Finite.card_option,Nat.card_congr (Equiv.optionSubtypeNe i),Nat.card_fin]
  let _ : Finite Cell := actual_origin_quotient_fan_cells_finite S i
  let _ : Finite Null := Finite.of_injective (Sum.inr : Null → Cell) Sum.inr_injective
  have hCard : Nat.card Null = Nat.card {t : Null // t ≠ root} + 1 := by
    rw [←Finite.card_option,Nat.card_congr (Equiv.optionSubtypeNe root)]
  rw [←hL,Nat.card_congr (actualOriginRootedLeafEquiv S i hn hf hArea h root)]
  omega

end WP.V5.Brownian.BC
