import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedRelabel
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCompact

/-! The original stable atlas together with its reordered copy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}



variable (σ : Equiv.Perm (Fin n))

def labels : Bool → Equiv.Perm (Fin n)
  | false => Equiv.refl _
  | true => σ

def copies (Y : ι → Family g n) : Bool × ι → Family g n :=
  fun i => SelectedChart.relabel (Y i.2) (labels σ i.1)

theorem atlas (h : StableMarkedFamilyOver.chartAtlas Y) :
    StableMarkedFamilyOver.chartAtlas (copies σ Y) := by
  intro X
  choose P C hu he hc using fun b => h (SelectedChart.relabel X (labels σ b).symm)
  refine ⟨fun i => P i.1 i.2,
    fun i => SelectedChart.relabelSpan (labels σ i.1) (C i.1 i.2),
    fun i => SelectedChart.universal_relabelSpan _ _ (hu i.1 i.2),
    fun i => he i.1 i.2, ?_⟩
  intro x
  obtain ⟨i, z, hz⟩ := hc false x
  exact ⟨(false, i), z, hz⟩

instance [∀ i, LocallyOfFiniteType (Y i).ground] (i : Bool × ι) :
    LocallyOfFiniteType (copies σ Y i).ground :=
  inferInstanceAs (LocallyOfFiniteType (Y i.2).ground)

def index (b : Bool) (i : Index Y) : Index (copies σ Y) :=
  ⟨(b, i.1), i.2⟩

def forget (i : Index (copies σ Y)) : Index Y := ⟨i.1.2, i.2⟩

def charts (P : Pieces Y d) : Pieces (copies σ Y) d := fun i =>
  let C := P (forget σ i)
  ⟨C.B, C.affine, C.j, C.immersion, C.coordinates, C.x, C.mem, C.center,
    fun j => C.frames (labels σ i.1.1 j)⟩

variable {T S W : Scheme.{0}} {q : T ⟶ ground} {p : S ⟶ ground}
    {D : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}

def span (C : MarkedChartSpan q p D F W) :
    MarkedChartSpan q p (relabelStableFamily D σ) (relabelStableFamily F σ) W where
  curve := C.curve
  projection := C.projection
  left := C.left
  right := C.right
  comm := C.comm
  toLeft := C.toLeft
  toRight := C.toRight
  leftCart := C.leftCart
  rightCart := C.rightCart
  marks i := C.marks (σ i)
  section_eq i := C.section_eq (σ i)
  leftMarks i := C.leftMarks (σ i)
  rightMarks i := C.rightMarks (σ i)

def undo (C : MarkedChartSpan q p (relabelStableFamily D σ) (relabelStableFamily F σ) W) :
    MarkedChartSpan q p D F W where
  curve := C.curve
  projection := C.projection
  left := C.left
  right := C.right
  comm := C.comm
  toLeft := C.toLeft
  toRight := C.toRight
  leftCart := C.leftCart
  rightCart := C.rightCart
  marks i := C.marks (σ.symm i)
  section_eq i := C.section_eq (σ.symm i)
  leftMarks i := by
    have h := C.leftMarks (σ.symm i)
    change _ = C.left ≫ D.prestable.marks (σ (σ.symm i)) at h
    rwa [σ.apply_symm_apply] at h
  rightMarks i := by
    have h := C.rightMarks (σ.symm i)
    change _ = C.right ≫ F.prestable.marks (σ (σ.symm i)) at h
    rwa [σ.apply_symm_apply] at h

theorem universal (C : MarkedChartSpan q p D F W) (h : C.Universal) :
    (span σ C).Universal := fun B => h (undo σ B)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Relabel
