import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponent
import Papers.WP.Proof.Local.SamplingFamily.Dirichlet
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Dirichlet

/-! The intrinsic area of a true component of the complement of the
designated waist is jointly Borel in the group, waist, and lifted root. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory ProbabilityTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.SamplingFamily WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Stage1

/-- The component in the literal quotient used by the local surface law. -/
def waistOpenSide (Γ : SurfaceGroup) (a : PSL2) (x : ℍ) : Set (OrbitSurface Γ) :=
  connectedComponentIn (projection Γ '' axisSet a)ᶜ (projection Γ x)

private theorem native_waist_side_eq_image (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : PSL2) (x : ℍ) :
    let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
    let e := liftHomeomorph Γ l
    e '' connectedComponentIn (π '' axisSet a)ᶜ (π x) = waistOpenSide Γ a x := by
  dsimp only
  let π := WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group
  let e := liftHomeomorph Γ l
  have he (z : ℍ) : e (π z) = projection Γ z := rfl
  have hTrace : e '' (π '' axisSet a) = projection Γ '' axisSet a := by
    rw [image_image]
    rfl
  by_cases hx : π x ∈ (π '' axisSet a)ᶜ
  · have h := e.image_connectedComponentIn hx
    rw [e.image_compl, hTrace, he] at h
    exact h
  · have hx' : projection Γ x ∉ (projection Γ '' axisSet a)ᶜ := by
      rwa [← hTrace, ← he, ← e.image_compl, e.injective.mem_set_image]
    rw [connectedComponentIn_eq_empty hx, image_empty, waistOpenSide, connectedComponentIn_eq_empty hx']

/-- A Borel membership test for the actual complement component, on the
same quotient as the pointed-surface law. The coherent lift is chosen
pointwise for the geometric proof only. -/
theorem sameWaistSide_iff_native_component (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : PSL2) (haΓ : a ∈ Γ.val.group) (ha : IsAxial a) (x y : ℍ) :
    sameWaistSide Γ a x y ↔ projection Γ y ∈ waistOpenSide Γ a x := by
  rw [sameWaistSide_iff_original_component Γ l a haΓ ha, ← native_waist_side_eq_image Γ l]
  exact (liftHomeomorph Γ l).injective.mem_set_image.symm

/-- Integrate the Borel section using the same actual Dirichlet transversal
used in the local law. This counts the whole complement component. -/
def waistOpenSideArea (Γ : SurfaceGroup) (a : PSL2) (x : ℍ) : ℝ≥0∞ :=
  (volume : Measure ℍ) (dirichletDomain Γ ∩ {y | sameWaistSide Γ a x y})

theorem measurable_waistOpenSideArea :
    Measurable (fun p : (SurfaceGroup × PSL2) × ℍ => waistOpenSideArea p.1.1 p.1.2 p.2) := by
  let P := (SurfaceGroup × PSL2) × ℍ
  have hDirichlet : MeasurableSet {p : P × ℍ | p.2 ∈ dirichletDomain p.1.1.1} :=
    measurableSet_dirichletRelation.preimage (measurable_fst.fst.fst.prodMk measurable_snd)
  have hSide : MeasurableSet {p : P × ℍ | sameWaistSide p.1.1.1 p.1.1.2 p.1.2 p.2} :=
    measurableSet_sameWaistSide.preimage
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact Kernel.measurable_kernel_prodMk_left (κ := Kernel.const P (volume : Measure ℍ))
    (hDirichlet.inter hSide)

theorem waistOpenSide_measurableSet (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : PSL2) (haΓ : a ∈ Γ.val.group) (ha : IsAxial a) (x : ℍ) :
    MeasurableSet (waistOpenSide Γ a x) := by
  let := CoherentLift.lift_discrete (Deck Γ) l
  let : T2Space (OrbitSurface Γ) := (liftHomeomorph Γ l).symm.isEmbedding.t2Space
  let B : Set ℍ := {y | sameWaistSide Γ a x y}
  have hf : Measurable (fun y : ℍ => ((Γ, a), (x, y))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hB : MeasurableSet B := measurableSet_sameWaistSide.preimage hf
  have hEq : projection Γ ⁻¹' waistOpenSide Γ a x = B := by
    ext y
    exact (sameWaistSide_iff_native_component Γ l a haΓ ha x y).symm
  let C := dirichletDomain Γ
  have hImg : projection Γ '' (B ∩ C) = waistOpenSide Γ a x := by
    rw [← hEq]
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      exact hy.1
    · intro q hq
      have hqC : q ∈ projection Γ '' C := by
        rw [WP.V5.Stage1.NativeQuotient.dirichletDomain_image Γ l]
        exact mem_univ q
      obtain ⟨y, hy, rfl⟩ := hqC
      exact ⟨y, ⟨hq, hy⟩, rfl⟩
  rw [← hImg]
  exact (hB.inter (measurable_dirichletDomain Γ)).image_of_continuousOn_injOn
    (continuous_projection Γ).continuousOn
    ((WP.V5.Stage1.NativeQuotient.dirichletDomain_injOn Γ).mono inter_subset_right)

theorem waistOpenSideArea_eq_area (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : PSL2) (haΓ : a ∈ Γ.val.group) (ha : IsAxial a) (x : ℍ) :
    waistOpenSideArea Γ a x = area Γ (waistOpenSide Γ a x) := by
  have h := waistOpenSide_measurableSet Γ l a haΓ ha x
  rw [area, Measure.map_apply (measurable_projection Γ) h,
    Measure.restrict_apply ((measurable_projection Γ) h)]
  have hEq : projection Γ ⁻¹' waistOpenSide Γ a x = {y | sameWaistSide Γ a x y} := by
    ext y
    exact (sameWaistSide_iff_native_component Γ l a haΓ ha x y).symm
  rw [hEq, inter_comm]
  rfl

/-- The open side containing the point has positive finite physical
area. This test excludes points on the waist, whose component is empty. -/
theorem measurableSet_finite_waistOpenSide :
    MeasurableSet {p : (SurfaceGroup × PSL2) × ℍ |
      0 < waistOpenSideArea p.1.1 p.1.2 p.2 ∧ waistOpenSideArea p.1.1 p.1.2 p.2 < ⊤} :=
  measurableSet_Ioo.preimage measurable_waistOpenSideArea

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
