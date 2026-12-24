import Papers.WP.Proof.Geometry.ActualFilledNormal.LocalAtlasBall

/-! Open atlas pieces glue once both coordinate maps agree on their actual
physical overlap. The union also inherits their exact pointwise tensors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.ActualFilledNormal

/-- Glue actual open local maps with their inverse maps at once. Each map
on the union agrees on the full source or target of every original piece. -/
theorem exists_openPartialHomeomorph_of_agreement
    {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Nonempty X] [Nonempty Y]
    (f : ι → OpenPartialHomeomorph X Y)
    (hFor : ∀ i j, EqOn (f i) (f j) ((f i).source ∩ (f j).source))
    (hBack : ∀ i j, EqOn (f i).symm (f j).symm ((f i).target ∩ (f j).target)) :
    ∃ e : OpenPartialHomeomorph X Y,
      e.source = ⋃ i, (f i).source ∧ e.target = ⋃ i, (f i).target ∧
      (∀ i, EqOn e (f i) (f i).source) ∧
      (∀ i, EqOn e.symm (f i).symm (f i).target) := by
  classical
  let A := ⋃ i, (f i).source
  let B := ⋃ i, (f i).target
  let forward (x : X) := if hx : x ∈ A then f (mem_iUnion.mp hx).choose x else Classical.choice ‹Nonempty Y›
  let inv (y : Y) := if hy : y ∈ B then (f (mem_iUnion.mp hy).choose).symm y else Classical.choice ‹Nonempty X›
  have ht (i : ι) (x : X) (hx : x ∈ (f i).source) : forward x = f i x := by
    have ha : x ∈ A := mem_iUnion.mpr ⟨i,hx⟩
    dsimp only [forward]
    rw [dite_eq_left ha]
    exact hFor _ i ⟨(mem_iUnion.mp ha).choose_spec,hx⟩
  have hi (i : ι) (y : Y) (hy : y ∈ (f i).target) : inv y = (f i).symm y := by
    have hb : y ∈ B := mem_iUnion.mpr ⟨i,hy⟩
    dsimp only [inv]
    rw [dite_eq_left hb]
    exact hBack _ i ⟨(mem_iUnion.mp hb).choose_spec,hy⟩
  have hA : IsOpen A := isOpen_iUnion (fun i => (f i).open_source)
  have hB : IsOpen B := isOpen_iUnion (fun i => (f i).open_target)
  let E : OpenPartialHomeomorph X Y := {
    toFun := forward
    invFun := inv
    source := A
    target := B
    map_source' := fun x hx => by
      obtain ⟨i,h⟩ := mem_iUnion.mp hx
      rw [ht i x h]
      exact mem_iUnion.mpr ⟨i,(f i).map_source h⟩
    map_target' := fun y hy => by
      obtain ⟨i,h⟩ := mem_iUnion.mp hy
      rw [hi i y h]
      exact mem_iUnion.mpr ⟨i,(f i).map_target h⟩
    left_inv' := fun x hx => by
      obtain ⟨i,h⟩ := mem_iUnion.mp hx
      rw [ht i x h,hi i _ ((f i).map_source h),(f i).left_inv h]
    right_inv' := fun y hy => by
      obtain ⟨i,h⟩ := mem_iUnion.mp hy
      rw [hi i y h,ht i _ ((f i).map_target h),(f i).right_inv h]
    continuousOn_toFun := hA.continuousOn_iff.mpr (fun x hx => by
      obtain ⟨i,h⟩ := mem_iUnion.mp hx
      have hN := (f i).open_source.mem_nhds h
      apply ((f i).continuousOn.continuousAt hN).congr_of_eventuallyEq
      filter_upwards [hN] with x hx using ht i x hx)
    continuousOn_invFun := hB.continuousOn_iff.mpr (fun y hy => by
      obtain ⟨i,h⟩ := mem_iUnion.mp hy
      have hN := (f i).open_target.mem_nhds h
      apply ((f i).continuousOn_symm.continuousAt hN).congr_of_eventuallyEq
      filter_upwards [hN] with y hy using hi i y hy)
    open_source := hA
    open_target := hB }
  exact ⟨E,rfl,rfl,fun i _ hx => ht i _ hx,fun i _ hy => hi i _ hy⟩

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle

section ArbitraryArea
variable (G K : Subgroup SL(2, ℝ))
  [DiscreteTopology G] [IsCancelSMul G ℍ] [DiscreteTopology K] [IsCancelSMul K ℍ]

/-- The union of compatible actual local maps inherits the same tensors.
An open piece containing the point suffices to identify the real derivative. -/
theorem groupFilledTensorPullback_of_agreement_on_open_cover
    {ι : Type*} (e : OpenPartialHomeomorph (FilledPoint G) (FilledPoint K))
    (f : ι → OpenPartialHomeomorph (FilledPoint G) (FilledPoint K))
    (hCover : e.source ⊆ ⋃ i, (f i).source) (hEq : ∀ i, EqOn e (f i) (f i).source)
    (hTensor : ∀ i, GroupFilledTensorPullback G K (f i)) :
    GroupFilledTensorPullback G K e := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover hx)
  have hValue : e x = f i x := hEq i hi
  let A := chartAt ℂ x
  have hxA : x ∈ A.source := mem_chart_source ℂ x
  have hT : A x ∈ A.target := A.map_source hxA
  have hCont : ContinuousAt A.symm (A x) := A.continuousOn_symm.continuousAt (A.open_target.mem_nhds hT)
  have hNear := hCont.eventually ((f i).open_source.mem_nhds (show A.symm (A x) ∈ (f i).source by
    rwa [A.left_inv hxA]))
  have hGerm : groupFilledLocalCoordinateMap G K e x =ᶠ[𝓝 (A x)] groupFilledLocalCoordinateMap G K (f i) x := by
    filter_upwards [hNear] with z hz
    change chartAt ℂ (e x) (e (A.symm z)) = chartAt ℂ (f i x) (f i (A.symm z))
    rw [hValue,hEq i hz]
  obtain ⟨hd,ht⟩ := hTensor i x hi
  refine ⟨hd.congr_of_eventuallyEq hGerm,fun v => ?_⟩
  rw [hGerm.fderiv_eq,hValue]
  exact ht v

end ArbitraryArea

variable {Γ Δ : SurfaceGroup} {n m : ℕ}
  (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Δ m)
local instance unionFirstDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance unionFirstFree : IsCancelSMul C.lift.group ℍ := C.free
local instance unionSecondDiscrete : DiscreteTopology D.lift.group := D.discrete
local instance unionSecondFree : IsCancelSMul D.lift.group ℍ := D.free

/-- The union of compatible actual local maps inherits the same tensors.
An open piece containing the point suffices to identify the real derivative. -/
theorem filledTensorPullback_of_agreement_on_open_cover
    {ι : Type*} (e : OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group))
    (f : ι → OpenPartialHomeomorph (FilledPoint C.lift.group) (FilledPoint D.lift.group))
    (hCover : e.source ⊆ ⋃ i, (f i).source) (hEq : ∀ i, EqOn e (f i) (f i).source)
    (hTensor : ∀ i, FilledTensorPullback C D (f i)) :
    FilledTensorPullback C D e := by
  have hF : ∀ i, GroupFilledTensorPullback C.lift.group D.lift.group (f i) := by
    simpa only [GroupFilledTensorPullback,FilledTensorPullback,
      groupPointCoefficient_eq_pointCoefficient,filledLocalCoordinateMap] using hTensor
  simpa only [GroupFilledTensorPullback,FilledTensorPullback,
    groupPointCoefficient_eq_pointCoefficient,filledLocalCoordinateMap] using
      groupFilledTensorPullback_of_agreement_on_open_cover C.lift.group D.lift.group e f hCover hEq hF

end WP.V5.Spectral.ActualFilledNormal
