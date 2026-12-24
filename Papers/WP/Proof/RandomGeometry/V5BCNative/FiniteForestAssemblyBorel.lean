import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestAngularMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.FiniteForestMarkedEncoding
import Papers.WP.Proof.RandomGeometry.V5BCNative.OrdinaryOffspring.BlackRootGraftShapeKernel

/-! The actual full angular assembly is Borel on the entire original
dependent forest carrier. The finite tuple of original child shapes
indexes the measurable coordinate equivalences. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Brownian.BC.FiniteForestCoding

open MeasureTheory Set Common VertexRoot OrdinaryOffspring CyclicReroot
open WP.V5.Brownian.BC.Geometry
open scoped ENNReal

private def coordinatesAt (s : Shape) (t : FiniteTree) : Coordinates s := by
  classical
  exact if h : t.1 = s then cast (congrArg Coordinates h) t.2 else 0

private theorem coordinatesAt_self (t : FiniteTree) :
    (⟨t.1,coordinatesAt t.1 t⟩ : FiniteTree) = t := by
  cases t
  unfold coordinatesAt
  rw [dite_eq_left rfl]
  rfl

private theorem measurable_coordinatesAt (s : Shape) : Measurable (coordinatesAt s) := by
  classical
  apply WP.V5.BC.measurable_sigma_sections
  intro a
  by_cases h : a = s
  · subst a
    change Measurable (fun x : Coordinates s => coordinatesAt s ⟨s,x⟩)
    have he (x : Coordinates s) : coordinatesAt s ⟨s,x⟩ = x := by
      unfold coordinatesAt
      rw [dite_eq_left rfl]
      rfl
    simp_rw [he]
    exact measurable_id
  · change Measurable (fun x : Coordinates a => coordinatesAt s ⟨a,x⟩)
    have he (x : Coordinates a) : coordinatesAt s ⟨a,x⟩ = 0 := by
      unfold coordinatesAt
      rw [dite_eq_right h]
    simp_rw [he]
    exact measurable_const

private theorem measurable_switch_countable {A B I : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace I] [Countable I] [MeasurableSingletonClass I]
    (tag : A → I) (ht : Measurable tag) (f : I → A → B) (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x => f (tag x) x) := by
  intro S hS
  have he : (fun x => f (tag x) x) ⁻¹' S =
      ⋃ i : I, (tag ⁻¹' {i}) ∩ ((f i) ⁻¹' S) := by
    ext x
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨tag x,rfl,hx⟩
    · intro hx
      obtain ⟨i,hi,hF⟩ := mem_iUnion.mp hx
      have he : tag x = i := hi
      simpa only [mem_preimage,he] using hF
  rw [he]
  exact MeasurableSet.iUnion (fun i => (ht (measurableSet_singleton i)).inter (hf i hS))

private def slotShape (p : PatchShape) (s : BlackPort p → Shape) (i : LeafIndex p.shape) :
    Shape := by
  classical
  exact if h : p.redLeaf = some i then .nil else s ⟨i,h⟩

private def fixedSlotCoordinates (p : PatchShape) (s : BlackPort p → Shape)
    (i : LeafIndex p.shape) (y : ∀ j, Coordinates (s j)) : Coordinates (slotShape p s i) := by
  classical
  exact if h : p.redLeaf = some i then
    cast (congrArg Coordinates (by simp [slotShape,h] : (.nil : Shape) = slotShape p s i))
      WP.V5.BC.emptyCoordinates
  else cast (congrArg Coordinates (by simp [slotShape,h] : s ⟨i,h⟩ = slotShape p s i)) (y ⟨i,h⟩)

private theorem measurable_coordinate_cast {s t : Shape} (h : s = t) :
    Measurable (cast (congrArg Coordinates h)) := by
  cases h
  exact measurable_id

private theorem measurable_fixedSlotCoordinates (p : PatchShape) (s : BlackPort p → Shape)
    (i : LeafIndex p.shape) : Measurable (fixedSlotCoordinates p s i) := by
  classical
  by_cases h : p.redLeaf = some i
  · let hS : (.nil : Shape) = slotShape p s i := by simp [slotShape,h]
    have he : fixedSlotCoordinates p s i =
        fun _ => cast (congrArg Coordinates hS) WP.V5.BC.emptyCoordinates := by
      funext y
      unfold fixedSlotCoordinates
      rw [dite_eq_left h]
    rw [he]
    exact measurable_const
  · let hS : s ⟨i,h⟩ = slotShape p s i := by simp [slotShape,h]
    have he : fixedSlotCoordinates p s i =
        fun y => cast (congrArg Coordinates hS) (y ⟨i,h⟩) := by
      funext y
      unfold fixedSlotCoordinates
      rw [dite_eq_right h]
    rw [he]
    exact (measurable_coordinate_cast hS).comp (measurable_pi_apply (⟨i,h⟩ : BlackPort p))

private def fixedEncodeTree (p : PatchShape) (s : BlackPort p → Shape)
    (x : Coordinates p.shape) (y : ∀ j, Coordinates (s j)) : FiniteTree :=
  ⟨_,assembleForestAngles p.shape (slotShape p s) (x,fun i => fixedSlotCoordinates p s i y)⟩

private theorem measurable_fixedEncodeTree (p : PatchShape) (s : BlackPort p → Shape) :
    Measurable (fun z : Coordinates p.shape × (∀ j, Coordinates (s j)) =>
      fixedEncodeTree p s z.1 z.2) := by
  exact (WP.V5.BC.measurable_sigma_inclusion _).comp
    ((assembleForestAngles p.shape (slotShape p s)).measurable.comp
      (measurable_fst.prodMk (Measurable.of_eval fun i =>
        (measurable_fixedSlotCoordinates p s i).comp measurable_snd)))

private theorem pack_cast_coordinates {s t : Shape} (h : s = t) (x : Coordinates s) :
    (⟨s,x⟩ : FiniteTree) = ⟨t,cast (congrArg Coordinates h) x⟩ := by
  cases h
  rfl

private theorem forestSlotTree_with_shapes (d : FiniteForestSeed) (i : LeafIndex d.1.shape) :
    let s (j : BlackPort d.1) := (d.2.2 j).1
    let y (j : BlackPort d.1) := (d.2.2 j).2
    forestSlotTree d i = ⟨slotShape d.1 s i,fixedSlotCoordinates d.1 s i y⟩ := by
  intro s y
  classical
  by_cases h : d.1.redLeaf = some i
  · rw [forestSlotTree_red d i h]
    simp only [fixedSlotCoordinates,dite_eq_left h]
    exact pack_cast_coordinates (by simp [slotShape,h]) _
  · rw [forestSlotTree_black d i h]
    simp only [fixedSlotCoordinates,dite_eq_right h]
    have hs : (d.2.2 ⟨i,h⟩).1 = slotShape d.1 s i := by
      change s ⟨i,h⟩ = _
      unfold slotShape
      rw [dite_eq_right h]
    exact pack_cast_coordinates hs _

private theorem fullForestTree_fixedEncodeTree (d : FiniteForestSeed) :
    fullForestTree d = fixedEncodeTree d.1 (fun j => (d.2.2 j).1)
      d.2.1.1 (fun j => (d.2.2 j).2) := by
  let build (t : LeafIndex d.1.shape → FiniteTree) : FiniteTree :=
    ⟨_,assembleForestAngles d.1.shape (fun i => (t i).1) (d.2.1.1,fun i => (t i).2)⟩
  change build (forestSlotTree d) =
    build (fun i => ⟨slotShape d.1 (fun j => (d.2.2 j).1) i,
      fixedSlotCoordinates d.1 (fun j => (d.2.2 j).1) i (fun j => (d.2.2 j).2)⟩)
  exact congrArg build (funext (forestSlotTree_with_shapes d))

local instance forestShapesMeasurableSpace : MeasurableSpace Shape := ⊤
local instance forestShapesMeasurableSingleton : MeasurableSingletonClass Shape := ⟨fun _ => trivial⟩

private theorem measurable_finiteTree_shape : Measurable (fun t : FiniteTree => t.1) :=
  WP.V5.BC.measurable_sigma_sections _ (fun _ => measurable_const)

private abbrev ForestFibre (p : PatchShape) :=
  (Coordinates p.shape × PatchRootMark p) × FiniteChildren p

private def forestShapeArray (p : PatchShape) (z : ForestFibre p) (j : BlackPort p) := (z.2 j).1

private def forestEncodingAtShapes (p : PatchShape) (s : BlackPort p → Shape)
    (z : ForestFibre p) : FiniteTree :=
  fixedEncodeTree p s z.1.1 (fun j => coordinatesAt (s j) (z.2 j))

private theorem measurable_forestShapeArray (p : PatchShape) : Measurable (forestShapeArray p) := by
  apply Measurable.of_eval
  intro j
  exact measurable_finiteTree_shape.comp ((measurable_pi_apply j).comp measurable_snd)

private theorem measurable_forestEncodingAtShapes (p : PatchShape) (s : BlackPort p → Shape) :
    Measurable (forestEncodingAtShapes p s) := by
  let g (z : ForestFibre p) : Coordinates p.shape × (∀ j, Coordinates (s j)) :=
    (z.1.1,fun j => coordinatesAt (s j) (z.2 j))
  have hX : Measurable (fun z : ForestFibre p => z.1.1) := measurable_fst.fst
  have hKids (j : BlackPort p) : Measurable (fun z : ForestFibre p => z.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hY : Measurable (fun z : ForestFibre p => fun j => coordinatesAt (s j) (z.2 j)) := by
    apply Measurable.of_eval
    intro j
    exact (measurable_coordinatesAt (s j)).comp (hKids j)
  have hg : Measurable g := hX.prodMk hY
  change Measurable ((fun z : Coordinates p.shape × (∀ j, Coordinates (s j)) =>
    fixedEncodeTree p s z.1 z.2) ∘ g)
  exact (measurable_fixedEncodeTree p s).comp hg

private theorem exact_forestEncodingAtShapes (p : PatchShape) (z : ForestFibre p) :
    fullForestTree ⟨p,z⟩ = forestEncodingAtShapes p (forestShapeArray p z) z := by
  let d : FiniteForestSeed := ⟨p,z⟩
  let kids : FiniteChildren p := fun j =>
    ⟨forestShapeArray p z j, coordinatesAt (forestShapeArray p z j) (z.2 j)⟩
  let d' : FiniteForestSeed := ⟨p,z.1,kids⟩
  have hKids : kids = z.2 := funext fun j => coordinatesAt_self (z.2 j)
  have hEq : d' = d := congrArg (fun a : FiniteChildren p =>
    (⟨p,z.1,a⟩ : FiniteForestSeed)) hKids
  have hTree := fullForestTree_fixedEncodeTree d'
  change fullForestTree d' = forestEncodingAtShapes p (forestShapeArray p z) z at hTree
  exact (congrArg fullForestTree hEq.symm).trans hTree

/-- The exact whole decoded, re-rooted angle tree is a measurable function
of the original finite root decoration and all child slots. -/
theorem measurable_fullForestTree : Measurable fullForestTree := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun z : ForestFibre p => fullForestTree ⟨p,z⟩)
  rw [funext (exact_forestEncodingAtShapes p)]
  exact measurable_switch_countable (forestShapeArray p) (measurable_forestShapeArray p)
    (forestEncodingAtShapes p) (measurable_forestEncodingAtShapes p)

open FiniteUniformRootMark

private def assembleMarkedAngles (p : PatchShape) (s : LeafIndex p.shape → Shape)
    (i : InteriorIndex p) (x : Coordinates p.shape) (y : ∀ j, Coordinates (s j))
    (j : ℕ) (z : Triangle) : MarkedCode :=
  let m := assembledForestIndex p s i
  ⟨assembledForestShape p s,assembleForestAngles p.shape s (x,y),m,
    ⟨j % indexDegree m,Nat.mod_lt _ (indexDegree_pos m)⟩,z⟩

private theorem actual_fullForestMarkedCode_as_slots (d : FiniteForestSeed) :
    fullForestMarkedCode d =
      assembleMarkedAngles d.1 (fun i => (forestSlotTree d i).1) d.2.1.2.1 d.2.1.1
        (fun i => (forestSlotTree d i).2) d.2.1.2.2.1.val d.2.1.2.2.2 := by
  refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ?_))
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
  apply Fin.ext
  have h := (fullForestMarkedCode d).2.2.2.1.isLt
  change d.2.1.2.2.1.val < _ at h
  exact (Nat.mod_eq_of_lt h).symm

private theorem measurable_patchMarkCorner (p : PatchShape) :
    Measurable (fun m : PatchRootMark p => m.2.1.val) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro i
  exact (measurable_of_countable Fin.val).comp measurable_fst

private theorem measurable_patchMarkPoint (p : PatchShape) :
    Measurable (fun m : PatchRootMark p => m.2.2) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro i
  exact measurable_snd

private theorem measurable_patchMarkIndex (p : PatchShape) :
    Measurable (fun m : PatchRootMark p => m.1) := by
  apply WP.V5.BC.measurable_sigma_sections
  intro i
  exact measurable_const

private abbrev MarkedForestShapes (p : PatchShape) :=
  (BlackPort p → Shape) × InteriorIndex p

private def markedForestShapeArray (p : PatchShape) (z : ForestFibre p) : MarkedForestShapes p :=
  (forestShapeArray p z,z.1.2.1)

private def markedForestEncodingAtShapes (p : PatchShape) (u : MarkedForestShapes p)
    (z : ForestFibre p) : MarkedCode :=
  assembleMarkedAngles p (slotShape p u.1) u.2 z.1.1
    (fun i => fixedSlotCoordinates p u.1 i (fun j => coordinatesAt (u.1 j) (z.2 j)))
    z.1.2.2.1.val z.1.2.2.2

private theorem measurable_markedForestEncodingAtShapes (p : PatchShape) (u : MarkedForestShapes p) :
    Measurable (markedForestEncodingAtShapes p u) := by
  let s := slotShape p u.1
  let S := assembledForestShape p s
  let i := assembledForestIndex p s u.2
  let Y (z : ForestFibre p) (a : LeafIndex p.shape) :=
    fixedSlotCoordinates p u.1 a (fun b => coordinatesAt (u.1 b) (z.2 b))
  have hChild (b : BlackPort p) : Measurable (fun z : ForestFibre p => z.2 b) :=
    (measurable_pi_apply b).comp measurable_snd
  have hDims : Measurable (fun z : ForestFibre p => fun b => coordinatesAt (u.1 b) (z.2 b)) :=
    Measurable.of_eval fun b => (measurable_coordinatesAt (u.1 b)).comp (hChild b)
  have hY : Measurable Y :=
    Measurable.of_eval fun a => (measurable_fixedSlotCoordinates p u.1 a).comp hDims
  have hX : Measurable (fun z : ForestFibre p => z.1.1) := measurable_fst.fst
  have hA : Measurable (fun z : ForestFibre p => assembleForestAngles p.shape s (z.1.1,Y z)) :=
    (assembleForestAngles p.shape s).measurable.comp (hX.prodMk hY)
  let corner (k : ℕ) : Fin (indexDegree i) := ⟨k % indexDegree i,Nat.mod_lt _ (indexDegree_pos i)⟩
  have hM : Measurable (fun z : ForestFibre p => z.1.2) := measurable_snd.comp measurable_fst
  have hCorner : Measurable (fun z : ForestFibre p => corner z.1.2.2.1.val) :=
    (measurable_of_countable corner).comp ((measurable_patchMarkCorner p).comp hM)
  have hPoint : Measurable (fun z : ForestFibre p => z.1.2.2.2) :=
    (measurable_patchMarkPoint p).comp hM
  have hMark : Measurable (fun z : ForestFibre p => (⟨i,corner z.1.2.2.1.val,z.1.2.2.2⟩ :
      Mark S)) := (WP.V5.BC.measurable_sigma_inclusion i).comp (hCorner.prodMk hPoint)
  exact (WP.V5.BC.measurable_sigma_inclusion S).comp (hA.prodMk hMark)

private theorem actual_markedForestEncodingAtShapes (p : PatchShape) (z : ForestFibre p) :
    fullForestMarkedCode ⟨p,z⟩ = markedForestEncodingAtShapes p (markedForestShapeArray p z) z := by
  let d : FiniteForestSeed := ⟨p,z⟩
  let build (t : LeafIndex p.shape → FiniteTree) :=
    assembleMarkedAngles p (fun i => (t i).1) z.1.2.1 z.1.1
      (fun i => (t i).2) z.1.2.2.1.val z.1.2.2.2
  let s := forestShapeArray p z
  let y (j : BlackPort p) := (z.2 j).2
  have hSlots : forestSlotTree d =
      fun i => ⟨slotShape p s i,fixedSlotCoordinates p s i y⟩ :=
    funext (forestSlotTree_with_shapes d)
  have hEncode : fullForestMarkedCode d = build (forestSlotTree d) :=
    actual_fullForestMarkedCode_as_slots d
  rw [hSlots] at hEncode
  have hY : ∀ j : BlackPort p, coordinatesAt (s j) (z.2 j) = y j := by
    intro j
    change coordinatesAt (z.2 j).1 (z.2 j) = (z.2 j).2
    generalize hz : z.2 j = t
    cases t with
    | mk a x =>
      unfold coordinatesAt
      rw [dite_eq_left rfl]
      rfl
  have hYEq : (fun j => coordinatesAt (s j) (z.2 j)) = y := funext hY
  change fullForestMarkedCode d =
    assembleMarkedAngles p (slotShape p s) z.1.2.1 z.1.1
      (fun i => fixedSlotCoordinates p s i (fun j => coordinatesAt (s j) (z.2 j)))
      z.1.2.2.1.val z.1.2.2.2
  rw [hYEq]
  exact hEncode

/-- The original full marked code is a Borel deterministic assembly of
every literal forest seed with its stored original triangle point. -/
theorem measurable_fullForestMarkedCode : Measurable fullForestMarkedCode := by
  apply WP.V5.BC.measurable_sigma_sections
  intro p
  change Measurable (fun z : ForestFibre p => fullForestMarkedCode ⟨p,z⟩)
  rw [funext (actual_markedForestEncodingAtShapes p)]
  have hTag : Measurable (markedForestShapeArray p) :=
    (measurable_forestShapeArray p).prodMk
      ((measurable_patchMarkIndex p).comp (measurable_snd.comp measurable_fst))
  exact measurable_switch_countable (markedForestShapeArray p) hTag
    (markedForestEncodingAtShapes p) (measurable_markedForestEncodingAtShapes p)

private theorem slotShape_black (p : PatchShape) (a : BlackPort p → Shape) (j : BlackPort p) :
    a j = slotShape p a j.val := by
  classical
  rw [slotShape,dite_eq_right j.property]

private theorem slotShape_red (p : PatchShape) (a : BlackPort p → Shape)
    (j : LeafIndex p.shape) (h : p.redLeaf = some j) : (.nil : Shape) = slotShape p a j := by
  classical
  rw [slotShape,dite_eq_left h]

private theorem fixedSlotCoordinates_black (p : PatchShape) (a : BlackPort p → Shape)
    (x : ∀ j, Coordinates (a j)) (j : BlackPort p) :
    fixedSlotCoordinates p a j.val x = cast (congrArg Coordinates (slotShape_black p a j)) (x j) := by
  classical
  rw [fixedSlotCoordinates,dite_eq_right j.property]

private theorem coordinate_cast_map_angleVolume {s t : Shape} (h : s = t) :
    (WP.V5.BC.angleVolume s).map (cast (congrArg Coordinates h)) = WP.V5.BC.angleVolume t := by
  cases h
  exact Measure.map_id

private def fixedSlotEquiv (p : PatchShape) (a : BlackPort p → Shape) :
    (∀ j, Coordinates (a j)) ≃ᵐ (∀ j, Coordinates (slotShape p a j)) := by
  classical
  exact {
    toFun x j := fixedSlotCoordinates p a j x
    invFun y j := cast (congrArg Coordinates (slotShape_black p a j).symm) (y j.val)
    left_inv x := by
      funext j
      change cast (congrArg Coordinates (slotShape_black p a j).symm)
        (fixedSlotCoordinates p a j.val x) = x j
      rw [fixedSlotCoordinates_black]
      simp
    right_inv y := by
      funext j
      by_cases h : p.redLeaf = some j
      · letI : Subsingleton (Coordinates (slotShape p a j)) := by
          rw [← slotShape_red p a j h]
          infer_instance
        exact Subsingleton.elim _ _
      · let x (k : BlackPort p) :=
          cast (congrArg Coordinates (slotShape_black p a k).symm) (y k.val)
        change fixedSlotCoordinates p a j x = y j
        rw [fixedSlotCoordinates_black p a x (⟨j,h⟩ : BlackPort p)]
        dsimp [x]
        simp
    measurable_toFun := Measurable.of_eval (measurable_fixedSlotCoordinates p a)
    measurable_invFun := Measurable.of_eval (fun j =>
      (measurable_coordinate_cast (slotShape_black p a j).symm).comp (measurable_pi_apply j.val))
  }

private theorem fixedSlotEquiv_measurePreserving (p : PatchShape) (a : BlackPort p → Shape) :
    MeasurePreserving (fixedSlotEquiv p a)
      (Measure.pi fun j => WP.V5.BC.angleVolume (a j))
      (Measure.pi fun j => WP.V5.BC.angleVolume (slotShape p a j)) := by
  classical
  let S (j : LeafIndex p.shape) := p.redLeaf ≠ some j
  let R := {j : LeafIndex p.shape // ¬ S j}
  let D (j : LeafIndex p.shape) := Coordinates (slotShape p a j)
  let ν (j : LeafIndex p.shape) := WP.V5.BC.angleVolume (slotShape p a j)
  let E := MeasurableEquiv.piEquivPiSubtypeProd D S
  let μ := Measure.pi fun j => WP.V5.BC.angleVolume (a j)
  let f (x : ∀ j, Coordinates (a j)) (j : BlackPort p) :=
    cast (congrArg Coordinates (slotShape_black p a j)) (x j)
  let z (j : R) : D j.val :=
    cast (congrArg Coordinates (slotShape_red p a j.val (not_not.mp j.property)))
      WP.V5.BC.emptyCoordinates
  have hRed (j : R) : ν j.val = Measure.dirac (z j) := by
    let h := slotShape_red p a j.val (not_not.mp j.property)
    have hNil : WP.V5.BC.angleVolume .nil = Measure.dirac WP.V5.BC.emptyCoordinates := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure (ℝ × ℝ))) = _
      exact Measure.pi_of_empty _ _
    change WP.V5.BC.angleVolume (slotShape p a j.val) = _
    rw [← coordinate_cast_map_angleVolume h,hNil,Measure.map_dirac' (measurable_coordinate_cast h)]
  have hRedPi : (Measure.pi fun j : R => ν j.val) = Measure.dirac z := by
    letI (j : R) : IsProbabilityMeasure (ν j.val) := by rw [hRed]; infer_instance
    apply Measure.pi_eq
    intro T hT
    rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hT)]
    simp only [hRed,Measure.dirac_apply' _ (hT _)]
    simp only [Set.indicator_apply,Pi.one_apply,Set.mem_univ_pi]
    by_cases h : ∀ j, z j ∈ T j
    · simp [h]
    · push_neg at h
      obtain ⟨j,hj⟩ := h
      have hZero : (∏ k : R, if z k ∈ T k then (1 : ℝ≥0∞) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
      rw [hZero,if_neg (fun hh => hj (hh j))]
  have hF : Measurable f := Measurable.of_eval fun j =>
    (measurable_coordinate_cast (slotShape_black p a j)).comp (measurable_pi_apply j)
  have hBlack : μ.map f = Measure.pi (fun j : BlackPort p => ν j.val) := by
    let g (j : BlackPort p) := cast (congrArg Coordinates (slotShape_black p a j))
    letI (j : BlackPort p) : SigmaFinite ((WP.V5.BC.angleVolume (a j)).map (g j)) := by
      rw [coordinate_cast_map_angleVolume (slotShape_black p a j)]
      infer_instance
    change (Measure.pi fun j => WP.V5.BC.angleVolume (a j)).map (fun y j => g j (y j)) = _
    rw [Measure.pi_map_pi (fun j => (measurable_coordinate_cast (slotShape_black p a j)).aemeasurable)]
    congr 1
    funext j
    exact coordinate_cast_map_angleVolume (slotShape_black p a j)
  have hSplit (x : ∀ j, Coordinates (a j)) : E (fixedSlotEquiv p a x) = (f x,z) := by
    apply Prod.ext
    · funext j
      exact fixedSlotCoordinates_black p a x j
    · funext j
      change fixedSlotCoordinates p a j.val x = z j
      dsimp only [z]
      rw [fixedSlotCoordinates,dite_eq_left (not_not.mp j.property)]
  refine ⟨(fixedSlotEquiv p a).measurable,?_⟩
  apply E.measurableEmbedding.map_injective
  change (μ.map (fixedSlotEquiv p a)).map E = (Measure.pi ν).map E
  rw [Measure.map_map E.measurable (fixedSlotEquiv p a).measurable,
    (measurePreserving_piEquivPiSubtypeProd ν S).map_eq,hRedPi]
  let P (I : Fintype (BlackPort p)) :=
    @Measure.pi (BlackPort p) (fun j => D j.val) I (fun _ => inferInstance) (fun j => ν j.val)
  have hBlack' : μ.map f = P (Subtype.fintype S) :=
    hBlack.trans (congrArg P (Subsingleton.elim (blackPort_fintype p) (Subtype.fintype S)))
  change _ = (P (Subtype.fintype S)).prod (Measure.dirac z)
  rw [← hBlack',Measure.prod_dirac,Measure.map_map measurable_prodMk_right hF]
  congr 1
  funext x
  exact hSplit x

/-- In each exact complete shape fibre the angular assembly is an actual
measurable equivalence with unit Jacobian, including the unique empty
coordinate at any original red leaf. -/
def forestFixedAngularChart (p : PatchShape) (a : BlackPort p → Shape) :
    (Coordinates p.shape × (∀ j, Coordinates (a j))) ≃ᵐ
      Coordinates (assembledForestShape p (slotShape p a)) :=
  ((MeasurableEquiv.refl _).prodCongr (fixedSlotEquiv p a)).trans
    (assembleForestAngles p.shape (slotShape p a))

theorem forestFixedAngularChart_measurePreserving (p : PatchShape) (a : BlackPort p → Shape) :
    MeasurePreserving (forestFixedAngularChart p a)
      ((WP.V5.BC.angleVolume p.shape).prod (Measure.pi fun j => WP.V5.BC.angleVolume (a j)))
      (WP.V5.BC.angleVolume (assembledForestShape p (slotShape p a))) :=
  (assembleForestAngles_measurePreserving p.shape (slotShape p a)).comp
    ((MeasurePreserving.id _).prod (fixedSlotEquiv_measurePreserving p a))

def forestFixedShape (p : PatchShape) (a : BlackPort p → Shape) : Shape :=
  assembledForestShape p (slotShape p a)

def forestFixedIndex (p : PatchShape) (a : BlackPort p → Shape) (i : InteriorIndex p) :
    Index (forestFixedShape p a) :=
  assembledForestIndex p (slotShape p a) i

theorem forestFixedIndex_degree (p : PatchShape) (a : BlackPort p → Shape) (i : InteriorIndex p) :
    indexDegree (forestFixedIndex p a i) = interiorDegree p i := by
  let d : FiniteForestSeed := ⟨p,⟨0,i,⟨0,interiorDegree_pos p i⟩,triangleSide 0 0⟩,fun j => ⟨a j,0⟩⟩
  have hS : (fun j => (forestSlotTree d j).1) = slotShape p a :=
    funext fun j => congrArg Sigma.fst (forestSlotTree_with_shapes d j)
  have h := assembledForestIndex_degree d i
  rw [hS] at h
  exact h

theorem forestFixedIndex_injective (p : PatchShape) (a : BlackPort p → Shape) :
    Function.Injective (forestFixedIndex p a) := by
  intro i j h
  let d : FiniteForestSeed := ⟨p,⟨0,i,⟨0,interiorDegree_pos p i⟩,triangleSide 0 0⟩,fun j => ⟨a j,0⟩⟩
  have hS : (fun k => (forestSlotTree d k).1) = slotShape p a :=
    funext fun k => congrArg Sigma.fst (forestSlotTree_with_shapes d k)
  change assembledForestIndex p (slotShape p a) i = assembledForestIndex p (slotShape p a) j at h
  rw [← hS] at h
  have hV := congrArg (fun m => fullForestVertexEquiv d (indexEquiv (fullForestTree d) m)) h
  rw [assembledForestIndex_vertex,assembledForestIndex_vertex] at hV
  exact Sum.inl.inj hV

def forestFixedMark (p : PatchShape) (a : BlackPort p → Shape) (m : PatchRootMark p) :
    Mark (forestFixedShape p a) :=
  let i := forestFixedIndex p a m.1
  ⟨i,⟨m.2.1.val % indexDegree i,Nat.mod_lt _ (indexDegree_pos i)⟩,m.2.2⟩

/-- Within the same fixed shape array the literal marked code uses this
linear chart for its angles and exactly the transported original mark. -/
theorem fullForestMarkedCode_fixed_angular_chart (p : PatchShape) (a : BlackPort p → Shape)
    (x : Coordinates p.shape) (y : ∀ j, Coordinates (a j)) (m : PatchRootMark p) :
    fullForestMarkedCode ⟨p,⟨x,m⟩,fun j => ⟨a j,y j⟩⟩ =
      ⟨forestFixedShape p a,forestFixedAngularChart p a (x,y),forestFixedMark p a m⟩ := by
  let d : FiniteForestSeed := ⟨p,⟨x,m⟩,fun j => ⟨a j,y j⟩⟩
  let build (t : LeafIndex p.shape → FiniteTree) :=
    assembleMarkedAngles p (fun i => (t i).1) m.1 x (fun i => (t i).2) m.2.1.val m.2.2
  have h : fullForestMarkedCode d = build (forestSlotTree d) := actual_fullForestMarkedCode_as_slots d
  have hSlots : forestSlotTree d = fun j => ⟨slotShape p a j,fixedSlotCoordinates p a j y⟩ :=
    funext (forestSlotTree_with_shapes d)
  rw [hSlots] at h
  exact h

end WP.V5.Brownian.BC.FiniteForestCoding
