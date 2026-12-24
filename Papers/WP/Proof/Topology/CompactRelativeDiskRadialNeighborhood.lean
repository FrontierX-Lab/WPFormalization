import Papers.WP.Proof.Topology.SingleDiskRadialNeighborhood

set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric unitInterval _root_.Topology

namespace WP.Topology.RationalRelativeDisk
open WP.Topology.RationalSingleDisk

abbrev Plane := Fin 2 → ℝ
abbrev Disk := RationalHomology.unitDisk 2
abbrev Sphere := sphere (0 : Plane) 1

def innerRadius : ℝ := 1 / 3
def outerRadius : ℝ := 2 / 3

lemma radii : 0 < innerRadius ∧ innerRadius < outerRadius ∧ outerRadius < 1 := by
  norm_num [innerRadius, outerRadius]

/-- Exactly the already constructed characteristic-map conditions,
with no desired comparison data. -/
structure Attachment (X : Type) [TopologicalSpace X] (B : Set X) where
  characteristic : Plane → X
  continuous : ContinuousOn characteristic (closedBall 0 1)
  interior_bijective : BijOn characteristic (ball 0 1) Bᶜ
  boundary_maps : MapsTo characteristic (sphere 0 1) B
  covers : B ∪ characteristic '' closedBall 0 1 = univ

variable {X : Type} [TopologicalSpace X] {B : Set X} (c : Attachment X B)

def quotientMap (x : Disk) : X := c.characteristic x.val

lemma quotientMap_continuous : Continuous (quotientMap c) :=
  continuousOn_iff_continuous_domRestrict.mp c.continuous

lemma disk_norm_le (x : Disk) : ‖x.val‖ ≤ 1 := mem_closedBall_zero_iff.mp x.property

/-- The preimage statement is on the closed disk, not on an arbitrary extension to the plane. -/
lemma quotient_mem_boundary (x : Disk) : quotientMap c x ∈ B ↔ ‖x.val‖ = 1 := by
  constructor
  · intro hx
    have hn := disk_norm_le x
    by_contra he
    have ht : x.val ∈ ball (0 : Plane) 1 := mem_ball_zero_iff.mpr (lt_of_le_of_ne hn he)
    exact c.interior_bijective.mapsTo ht hx
  · intro hx
    exact c.boundary_maps (mem_sphere_zero_iff_norm.mpr hx)

lemma interior_fiber {x y : Disk} (hx : ‖x.val‖ < 1)
    (he : quotientMap c x = quotientMap c y) : x = y := by
  have hy : ‖y.val‖ < 1 := by
    have hn : ‖y.val‖ ≠ 1 := by
      intro hy
      have hb : quotientMap c x ∈ B := he.symm ▸ (quotient_mem_boundary c y).mpr hy
      exact (ne_of_lt hx) ((quotient_mem_boundary c x).mp hb)
    exact lt_of_le_of_ne (disk_norm_le y) hn
  exact Subtype.ext (c.interior_bijective.injOn (mem_ball_zero_iff.mpr hx)
    (mem_ball_zero_iff.mpr hy) he)

lemma quotient_fiber {x y : Disk} (he : quotientMap c x = quotientMap c y) :
    x = y ∨ ‖x.val‖ = 1 ∧ ‖y.val‖ = 1 := by
  by_cases hx : ‖x.val‖ < 1
  · exact Or.inl (interior_fiber c hx he)
  · have hx' : ‖x.val‖ = 1 := le_antisymm (disk_norm_le x) (le_of_not_gt hx)
    exact Or.inr ⟨hx', (quotient_mem_boundary c y).mp
      (he ▸ (quotient_mem_boundary c x).mpr hx')⟩

def innerImage : Set X := c.characteristic '' closedBall 0 innerRadius
def neighborhood : Set X := (innerImage c)ᶜ
def openCell : Set X := c.characteristic '' ball 0 outerRadius

lemma quotient_mem_innerImage (x : Disk) :
    quotientMap c x ∈ innerImage c ↔ ‖x.val‖ ≤ innerRadius := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hy' := mem_closedBall_zero_iff.mp hy
    let z : Disk := ⟨y, mem_closedBall_zero_iff.mpr (hy'.trans ((radii.2.1.trans radii.2.2).le))⟩
    have hz : z = x := interior_fiber c (hy'.trans_lt (radii.2.1.trans radii.2.2)) he
    exact hz ▸ hy'
  · intro hx
    exact ⟨x.val, mem_closedBall_zero_iff.mpr hx, rfl⟩

lemma quotient_mem_neighborhood (x : Disk) :
    quotientMap c x ∈ neighborhood c ↔ innerRadius < ‖x.val‖ := by
  change ¬quotientMap c x ∈ innerImage c ↔ _
  rw [quotient_mem_innerImage, not_le]

lemma quotient_mem_openCell (x : Disk) :
    quotientMap c x ∈ openCell c ↔ ‖x.val‖ < outerRadius := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hy' := mem_ball_zero_iff.mp hy
    let z : Disk := ⟨y, mem_closedBall_zero_iff.mpr (hy'.trans radii.2.2).le⟩
    have hz : z = x := interior_fiber c (hy'.trans radii.2.2) he
    exact hz ▸ hy'
  · intro hx
    exact ⟨x.val, mem_ball_zero_iff.mpr hx, rfl⟩

lemma boundary_subset_neighborhood : B ⊆ neighborhood c := by
  intro y hy
  rintro ⟨x, hx, he⟩
  exact c.interior_bijective.mapsTo
    (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hx).trans_lt
      (radii.2.1.trans radii.2.2))) (he ▸ hy)

def sumQuotient : B ⊕ Disk → X := Sum.elim Subtype.val (quotientMap c)

lemma sumQuotient_continuous : Continuous (sumQuotient c) :=
  continuous_sumElim.mpr ⟨continuous_subtype_val, quotientMap_continuous c⟩

lemma sumQuotient_surjective : Function.Surjective (sumQuotient c) := by
  intro y
  have hy : y ∈ B ∪ c.characteristic '' closedBall 0 1 := c.covers ▸ mem_univ y
  rcases hy with hy | ⟨x, hx, he⟩
  · exact ⟨.inl ⟨y, hy⟩, rfl⟩
  · exact ⟨.inr ⟨x, hx⟩, he⟩

variable [T2Space X]

lemma quotientMap_proper : IsProperMap (quotientMap c) :=
  (quotientMap_continuous c).isProperMap

lemma sumQuotient_proper (hB : IsCompact B) : IsProperMap (sumQuotient c) := by
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  exact (sumQuotient_continuous c).isProperMap

lemma sumQuotient_quotient (hB : IsCompact B) : IsQuotientMap (sumQuotient c) :=
  (sumQuotient_proper c hB).isClosedMap.isQuotientMap (sumQuotient_continuous c)
    (sumQuotient_surjective c)

lemma neighborhood_open : IsOpen (neighborhood c) := by
  have hc : IsCompact (innerImage c) :=
    (isCompact_closedBall (0 : Plane) innerRadius).image_of_continuousOn
    (c.continuous.mono (closedBall_subset_closedBall (radii.2.1.trans radii.2.2).le))
  exact hc.isClosed.isOpen_compl

omit [T2Space X] in
lemma openCell_subset_compl : openCell c ⊆ Bᶜ := by
  rintro y ⟨x, hx, rfl⟩
  exact c.interior_bijective.mapsTo (ball_subset_ball radii.2.2.le hx)

lemma openCell_open (hB : IsCompact B) : IsOpen (openCell c) := by
  apply (sumQuotient_quotient c hB).isOpen_preimage.mp
  apply isOpen_sum_iff.mpr
  constructor
  · have he : Sum.inl ⁻¹' (sumQuotient c ⁻¹' openCell c) = (∅ : Set B) := by
      ext p
      simp only [mem_preimage, sumQuotient, Sum.elim_inl, mem_empty_iff_false, iff_false]
      exact fun hp => openCell_subset_compl c hp p.property
    rw [he]
    exact isOpen_empty
  · have he : Sum.inr ⁻¹' (sumQuotient c ⁻¹' openCell c) =
        {x : Disk | ‖x.val‖ < outerRadius} := by
      ext x
      exact quotient_mem_openCell c x
    rw [he]
    exact isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const

lemma cover (hB : IsCompact B) (x : X) :
    x ∈ interior (neighborhood c) ∨ x ∈ interior (openCell c) := by
  rw [(neighborhood_open c).interior_eq, (openCell_open c hB).interior_eq]
  obtain ⟨p, rfl⟩ := sumQuotient_surjective c x
  rcases p with p | p
  · exact Or.inl (boundary_subset_neighborhood c p.property)
  · by_cases hp : innerRadius < ‖p.val‖
    · exact Or.inl ((quotient_mem_neighborhood c p).mpr hp)
    · exact Or.inr ((quotient_mem_openCell c p).mpr ((le_of_not_gt hp).trans_lt radii.2.1))


/-- The canonical topology on a subtype of a disjoint sum. -/
def sumPreimageHomeomorph {A D : Type} [TopologicalSpace A] [TopologicalSpace D]
    (S : Set (A ⊕ D)) : ((Sum.inl ⁻¹' S) ⊕ (Sum.inr ⁻¹' S)) ≃ₜ S :=
  (Equiv.subtypeSum (p := fun z => z ∈ S)).symm.toHomeomorphOfContinuousOpen
    (by
      have hc := continuous_sumElim.mpr
        ⟨(Topology.IsOpenEmbedding.inl.restrictPreimage S).continuous,
          (Topology.IsOpenEmbedding.inr.restrictPreimage S).continuous⟩
      exact hc.congr (fun p => by cases p <;> rfl))
    (by
      convert (Topology.IsOpenEmbedding.inl.restrictPreimage S).isOpenMap.sumElim
        (Topology.IsOpenEmbedding.inr.restrictPreimage S).isOpenMap using 1 <;>
        first | rfl | (funext p; cases p <;> rfl))

/-- A source homeomorphism keeps the entire old base, not only the attaching image. -/
def neighborhoodSourceHomeomorph : B ⊕ OuterDisk ≃ₜ sumQuotient c ⁻¹' neighborhood c := by
  let S := sumQuotient c ⁻¹' neighborhood c
  let left : B ≃ₜ (Sum.inl ⁻¹' S) :=
    { toFun := fun b => ⟨b, boundary_subset_neighborhood c b.property⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_subtype_val }
  let right : OuterDisk ≃ₜ (Sum.inr ⁻¹' S) :=
    { toFun := fun x => ⟨x.val, (quotient_mem_neighborhood c x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val, (quotient_mem_neighborhood c x.val).mp x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (left.sumCongr right).trans (sumPreimageHomeomorph S)

def neighborhoodParameterMap : B ⊕ OuterDisk → neighborhood c :=
  ((neighborhood c).restrictPreimage (sumQuotient c)) ∘ neighborhoodSourceHomeomorph c

omit [T2Space X] in
@[simp] lemma neighborhoodParameterMap_base (b : B) :
    (neighborhoodParameterMap c (.inl b)).val = b.val := rfl

omit [T2Space X] in
@[simp] lemma neighborhoodParameterMap_disk (x : OuterDisk) :
    (neighborhoodParameterMap c (.inr x)).val = quotientMap c x.val := rfl

lemma neighborhoodParameterMap_proper (hB : IsCompact B) :
    IsProperMap (neighborhoodParameterMap c) :=
  ((sumQuotient_proper c hB).restrictPreimage _).comp
    (neighborhoodSourceHomeomorph c).isProperMap

omit [T2Space X] in
lemma neighborhoodParameterMap_surjective : Function.Surjective (neighborhoodParameterMap c) :=
  ((sumQuotient_surjective c).restrictPreimage _).comp
    (neighborhoodSourceHomeomorph c).surjective

omit [T2Space X] in
lemma radial_fibers (t : I) {x y : B ⊕ OuterDisk}
    (he : neighborhoodParameterMap c x = neighborhoodParameterMap c y) :
    neighborhoodParameterMap c (Sum.map id (radial t) x) =
      neighborhoodParameterMap c (Sum.map id (radial t) y) := by
  have hq := congrArg Subtype.val he
  rcases x with b | x <;> rcases y with d | y
  all_goals simp only [Sum.map_inl, Sum.map_inr, id_eq]
  · exact he
  · change b.val = quotientMap c y.val at hq
    have hb : quotientMap c y.val ∈ B := hq ▸ b.property
    rw [radial_boundary t y ((quotient_mem_boundary c y.val).mp hb)]
    exact he
  · change quotientMap c x.val = d.val at hq
    have hb : quotientMap c x.val ∈ B := hq.symm ▸ d.property
    rw [radial_boundary t x ((quotient_mem_boundary c x.val).mp hb)]
    exact he
  · change quotientMap c x.val = quotientMap c y.val at hq
    rcases quotient_fiber c hq with h | ⟨hx, hy⟩
    · have hxy : x = y := Subtype.ext h
      rw [hxy]
    · rw [radial_boundary t x hx, radial_boundary t y hy]
      exact he

def productQuotient : I × (B ⊕ OuterDisk) → I × neighborhood c :=
  Prod.map id (neighborhoodParameterMap c)

lemma productQuotient_proper (hB : IsCompact B) : IsProperMap (productQuotient c) :=
  isProperMap_id.prodMap (neighborhoodParameterMap_proper c hB)

omit [T2Space X] in
lemma productQuotient_surjective : Function.Surjective (productQuotient c) :=
  Function.Surjective.prodMap Function.surjective_id (neighborhoodParameterMap_surjective c)

lemma productQuotient_quotient (hB : IsCompact B) : IsQuotientMap (productQuotient c) :=
  (productQuotient_proper c hB).isClosedMap.isQuotientMap (productQuotient_proper c hB).continuous
    (productQuotient_surjective c)

def radialLift (p : I × (B ⊕ OuterDisk)) : neighborhood c :=
  neighborhoodParameterMap c (Sum.map id (radial p.1) p.2)

omit [T2Space X] in
lemma radialLift_fibers {x y : I × (B ⊕ OuterDisk)}
    (he : productQuotient c x = productQuotient c y) :
    radialLift c x = radialLift c y := by
  have ht : x.1 = y.1 := congrArg (fun p : I × neighborhood c => p.1) he
  have hp : neighborhoodParameterMap c x.2 = neighborhoodParameterMap c y.2 :=
    congrArg (fun p : I × neighborhood c => p.2) he
  change neighborhoodParameterMap c (Sum.map id (radial x.1) x.2) =
    neighborhoodParameterMap c (Sum.map id (radial y.1) y.2)
  rw [ht]
  exact radial_fibers c y.1 hp

lemma continuous_radialLift (hB : IsCompact B) : Continuous (radialLift c) := by
  let e : (I × B) ⊕ (I × OuterDisk) ≃ₜ I × (B ⊕ OuterDisk) :=
    (Equiv.prodSumDistrib I B OuterDisk).symm.toHomeomorphOfContinuousOpen
      (by
        have hc : Continuous ((Sum.elim (Prod.map id Sum.inl) (Prod.map id Sum.inr)) :
            (I × B) ⊕ (I × OuterDisk) → I × (B ⊕ OuterDisk)) := by fun_prop
        exact hc.congr (fun p => by cases p <;> rfl))
      (by
        have hl : IsOpenMap (Prod.map (id : I → I) (Sum.inl : B → B ⊕ OuterDisk)) :=
          IsOpenMap.id.prodMap isOpenMap_inl
        have hr : IsOpenMap (Prod.map (id : I → I) (Sum.inr : OuterDisk → B ⊕ OuterDisk)) :=
          IsOpenMap.id.prodMap isOpenMap_inr
        convert hl.sumElim hr using 1; first | rfl | (funext p; cases p <;> rfl))
  have hc : Continuous (radialLift c ∘ e) := by
    apply continuous_sum_dom.mpr
    constructor
    · exact (neighborhoodParameterMap_proper c hB).continuous.comp
        (continuous_inl.comp continuous_snd)
    · exact (neighborhoodParameterMap_proper c hB).continuous.comp
        (continuous_inr.comp continuous_radial)
  exact (hc.comp e.symm.continuous).congr (fun _ => by simp)

def radialHomotopy : I × neighborhood c → neighborhood c :=
  RationalNativeGraph.descend (productQuotient c) (productQuotient_surjective c) (radialLift c)
    (fun _ _ he => radialLift_fibers c he)

lemma continuous_radialHomotopy (hB : IsCompact B) : Continuous (radialHomotopy c) :=
  RationalNativeGraph.continuous_descend _ (productQuotient_quotient c hB) _ _
    (continuous_radialLift c hB)

omit [T2Space X] in
lemma radialHomotopy_parameter (t : I) (p : B ⊕ OuterDisk) :
    radialHomotopy c (t, neighborhoodParameterMap c p) =
      neighborhoodParameterMap c (Sum.map id (radial t) p) :=
  RationalNativeGraph.descend_comp _ _ _ _ (t, p)

omit [T2Space X] in
@[simp] lemma radialHomotopy_zero (x : neighborhood c) : radialHomotopy c (0, x) = x := by
  obtain ⟨p, rfl⟩ := neighborhoodParameterMap_surjective c x
  rw [radialHomotopy_parameter]
  rcases p with b | p
  · rfl
  · simp only [Sum.map_inr, radial_zero]

omit [T2Space X] in
lemma radialHomotopy_one_mem_boundary (x : neighborhood c) : (radialHomotopy c (1, x)).val ∈ B := by
  obtain ⟨p, rfl⟩ := neighborhoodParameterMap_surjective c x
  rw [radialHomotopy_parameter]
  rcases p with b | p
  · exact b.property
  · change quotientMap c (radial 1 p).val ∈ B
    exact (quotient_mem_boundary c _).mpr (radial_one_norm p)

def boundaryInNeighborhood (b : B) : neighborhood c :=
  ⟨b.val, boundary_subset_neighborhood c b.property⟩

omit [T2Space X] in
lemma radialHomotopy_boundary (t : I) (b : B) :
    radialHomotopy c (t, boundaryInNeighborhood c b) = boundaryInNeighborhood c b := by
  have he : boundaryInNeighborhood c b = neighborhoodParameterMap c (.inl b) := rfl
  rw [he, radialHomotopy_parameter]
  rfl

def neighborhoodRetraction (x : neighborhood c) : B :=
  ⟨(radialHomotopy c (1, x)).val, radialHomotopy_one_mem_boundary c x⟩

lemma continuous_neighborhoodRetraction (hB : IsCompact B) :
    Continuous (neighborhoodRetraction c) :=
  (continuous_subtype_val.comp ((continuous_radialHomotopy c hB).comp
    (continuous_const.prodMk continuous_id))).subtype_mk _

omit [T2Space X] in
@[simp] lemma neighborhoodRetraction_boundary (b : B) :
    neighborhoodRetraction c (boundaryInNeighborhood c b) = b := by
  apply Subtype.ext
  exact congrArg (fun p : neighborhood c => p.val) (radialHomotopy_boundary c 1 b)

def neighborhoodHomotopyEquiv (hB : IsCompact B) :
    ContinuousMap.HomotopyEquiv (neighborhood c) B where
  toFun := ⟨neighborhoodRetraction c, continuous_neighborhoodRetraction c hB⟩
  invFun := ⟨boundaryInNeighborhood c, continuous_subtype_val.subtype_mk _⟩
  left_inv := ⟨(show ContinuousMap.Homotopy (ContinuousMap.id (neighborhood c))
    ((⟨boundaryInNeighborhood c, continuous_subtype_val.subtype_mk _⟩ : C(B, neighborhood c)).comp
      ⟨neighborhoodRetraction c, continuous_neighborhoodRetraction c hB⟩) from
    { toFun := radialHomotopy c
      continuous_toFun := continuous_radialHomotopy c hB
      map_zero_left := radialHomotopy_zero c
      map_one_left := fun x => Subtype.ext rfl }).symm⟩
  right_inv := by
    have he : (⟨neighborhoodRetraction c, continuous_neighborhoodRetraction c hB⟩ :
        C(neighborhood c, B)).comp
        ⟨boundaryInNeighborhood c, continuous_subtype_val.subtype_mk _⟩ = ContinuousMap.id B := by
      apply ContinuousMap.ext
      intro b
      exact neighborhoodRetraction_boundary c b
    rw [he]


def parameterSourceHomeomorph (T : Set Plane) (S : Set X)
    (hT : T ⊆ closedBall 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T) :
    T ≃ₜ (quotientMap c ⁻¹' S) where
  toFun x := ⟨⟨x.val, hT x.property⟩, (h _).mpr x.property⟩
  invFun x := ⟨x.val.val, (h _).mp x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def parameterMap (T : Set Plane) (S : Set X)
    (hT : T ⊆ closedBall 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T) : T → S :=
  (S.restrictPreimage (quotientMap c)) ∘ parameterSourceHomeomorph c T S hT h

lemma parameterMap_proper (T : Set Plane) (S : Set X)
    (hT : T ⊆ closedBall 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T) :
    IsProperMap (parameterMap c T S hT h) :=
  ((quotientMap_proper c).restrictPreimage S).comp
    (parameterSourceHomeomorph c T S hT h).isProperMap

omit [T2Space X] in
lemma parameterMap_surjective (T : Set Plane) (S : Set X)
    (hT : T ⊆ closedBall 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T)
    (hSB : S ⊆ Bᶜ) : Function.Surjective (parameterMap c T S hT h) := by
  intro y
  have hy : y.val ∈ B ∪ c.characteristic '' closedBall 0 1 := c.covers ▸ mem_univ y.val
  rcases hy with hy | ⟨u, hu, he⟩
  · exact False.elim (hSB y.property hy)
  · have hqu : quotientMap c ⟨u, hu⟩ ∈ S := by
      change c.characteristic u ∈ S
      rw [he]
      exact y.property
    have huT : u ∈ T := (h ⟨u, hu⟩).mp hqu
    exact ⟨⟨u, huT⟩, Subtype.ext he⟩

def interiorParameterHomeomorph (T : Set Plane) (S : Set X)
    (hT : T ⊆ ball 0 1) (h : ∀ x : Disk, quotientMap c x ∈ S ↔ x.val ∈ T)
    (hSB : S ⊆ Bᶜ) : T ≃ₜ S := by
  let hD : T ⊆ closedBall (0 : Plane) 1 := hT.trans ball_subset_closedBall
  have hp := parameterMap_proper c T S hD h
  have hq := hp.isClosedMap.isQuotientMap hp.continuous
    (parameterMap_surjective c T S hD h hSB)
  have hi : Function.Injective (parameterMap c T S hD h) := by
    intro x y he
    exact Subtype.ext (c.interior_bijective.injOn (hT x.property) (hT y.property)
      (congrArg Subtype.val he))
  exact (Equiv.ofBijective (parameterMap c T S hD h) ⟨hi, hq.surjective⟩).toHomeomorph
    (fun _ => hq.isOpen_preimage)

def openCellBallHomeomorph : ball (0 : Plane) outerRadius ≃ₜ openCell c :=
  interiorParameterHomeomorph c _ _ (ball_subset_ball radii.2.2.le) (fun x => by
    rw [quotient_mem_openCell]
    exact mem_ball_zero_iff.symm) (openCell_subset_compl c)

def overlapAnnulusHomeomorph : Annulus ≃ₜ ↥(neighborhood c ∩ openCell c) :=
  interiorParameterHomeomorph c {x | innerRadius < ‖x‖ ∧ ‖x‖ < outerRadius} _
    (fun _ hx => mem_ball_zero_iff.mpr (hx.2.trans radii.2.2)) (fun x => by
      change (quotientMap c x ∈ neighborhood c ∧ quotientMap c x ∈ openCell c) ↔ _
      rw [quotient_mem_neighborhood, quotient_mem_openCell]
      rfl) (fun _ h => openCell_subset_compl c h.2)

def openCellHomotopyEquiv : ContinuousMap.HomotopyEquiv (openCell c) Unit := by
  let : ContractibleSpace (ball (0 : Plane) outerRadius) :=
    (convex_ball (0 : Plane) outerRadius).contractibleSpace
      ⟨0, mem_ball_self (radii.1.trans radii.2.1)⟩
  exact (openCellBallHomeomorph c).symm.toHomotopyEquiv |>.trans
    (Classical.choice (ContractibleSpace.hequiv_unit (ball (0 : Plane) outerRadius)))

def overlapHomotopyEquiv : ContinuousMap.HomotopyEquiv ↥(neighborhood c ∩ openCell c) Sphere :=
  (overlapAnnulusHomeomorph c).symm.toHomotopyEquiv |>.trans annulusHomotopyEquiv

@[simp] lemma neighborhoodHomotopyEquiv_inverse (hB : IsCompact B) (x : B) :
    (neighborhoodHomotopyEquiv c hB).invFun x = boundaryInNeighborhood c x := rfl

end WP.Topology.RationalRelativeDisk
