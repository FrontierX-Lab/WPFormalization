import Papers.WP.Proof.AlgebraicGeometry.ActualStableSelectedChartImage
import Papers.WP.Proof.AlgebraicGeometry.StableMarkedFamilyRelabeling
import Mathlib.Logic.Equiv.Fintype

/-! Relabelling the actual comparison schemes for any ordered selection.
The base maps of every comparison are unchanged. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.SelectedChart

open StableMarkedFamilyOver NodalFreshMark

private abbrev U := Spec (CommRingCat.of ℂ)
private abbrev M (g n : ℕ) := StableMarkedFamilyOver U g n

variable {g n m : ℕ} {ι : Type}

variable {T S W : Scheme.{0}} {q : T ⟶ U} {p : S ⟶ U}
    {D : StableMarkedCurveFamily T g n} {F : StableMarkedCurveFamily S g n}

/-- Extend a bijection between two lists of retained markings. -/
theorem exists_perm (i j : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ k, σ (j k) = i k :=
  Equiv.Perm.exists_extending_pair j i j.injective i.injective

/-- Reorder the sections on exactly the same chart scheme. -/
def relabel (Y : M g n) (σ : Equiv.Perm (Fin n)) : M g n :=
  ⟨Y.base,Y.noetherian,Y.ground,relabelStableFamily Y.family σ⟩

variable (σ : Equiv.Perm (Fin n))

/-- Move a permutation from the test family to the chart. -/
def relabelSpan (C : MarkedChartSpan q p (relabelStableFamily D σ.symm) F W) :
    MarkedChartSpan q p D (relabelStableFamily F σ) W where
  curve := C.curve
  projection := C.projection
  left := C.left
  right := C.right
  comm := C.comm
  toLeft := C.toLeft
  toRight := C.toRight
  leftCart := C.leftCart
  rightCart := C.rightCart
  marks j := C.marks (σ j)
  section_eq j := C.section_eq (σ j)
  leftMarks j := by
    have h := C.leftMarks (σ j)
    change C.marks (σ j) ≫ C.toLeft = C.left ≫ D.prestable.marks (σ.symm (σ j)) at h
    rwa [σ.symm_apply_apply] at h
  rightMarks j := C.rightMarks (σ j)

private def undo (C : MarkedChartSpan q p D (relabelStableFamily F σ) W) :
    MarkedChartSpan q p (relabelStableFamily D σ.symm) F W where
  curve := C.curve
  projection := C.projection
  left := C.left
  right := C.right
  comm := C.comm
  toLeft := C.toLeft
  toRight := C.toRight
  leftCart := C.leftCart
  rightCart := C.rightCart
  marks j := C.marks (σ.symm j)
  section_eq j := C.section_eq (σ.symm j)
  leftMarks j := C.leftMarks (σ.symm j)
  rightMarks j := by
    have h := C.rightMarks (σ.symm j)
    change C.marks (σ.symm j) ≫ C.toRight = C.right ≫ F.prestable.marks (σ (σ.symm j)) at h
    rwa [σ.apply_symm_apply] at h

theorem universal_relabelSpan (C : MarkedChartSpan q p (relabelStableFamily D σ.symm) F W)
    (hc : C.Universal) : (relabelSpan σ C).Universal := by
  intro V B
  exact hc (undo σ B)

variable {i j : Fin m ↪ Fin n}

theorem stable_relabel (e : ∀ k, σ (j k) = i k) (h : StaysStable i F) :
    StaysStable j (relabelStableFamily F σ) := by
  have hi : j.trans σ.toEmbedding = i := Function.Embedding.ext e
  rw [← hi] at h
  intro K _ _ y
  exact h K y

theorem stable_undo (e : ∀ k, σ (j k) = i k) (h : StaysStable j D) :
    StaysStable i (relabelStableFamily D σ.symm) :=
  stable_relabel σ.symm (fun k => by rw [← e,σ.symm_apply_apply]) h

variable {Y : ι → M g n}

theorem Atlas.relabel (e : ∀ k, σ (j k) = i k) (h : Atlas i Y) :
    Atlas j (fun k => SelectedChart.relabel (Y k) σ) := by
  refine ⟨h.presented,fun k => stable_relabel σ e (h.stable k),?_⟩
  intro X hx
  obtain ⟨P,C,hc,he,hs⟩ := h.cover (SelectedChart.relabel X σ.symm) (stable_undo σ e hx)
  exact ⟨P,fun k => relabelSpan σ (C k),fun k => universal_relabelSpan σ (C k) (hc k),he,hs⟩

theorem Presented.relabel (e : ∀ k, σ (j k) = i k) (h : Presented i Y) :
    Presented j (fun k => SelectedChart.relabel (Y k) σ) := by
  refine ⟨h.presented,fun k => stable_relabel σ e (h.stable k),?_⟩
  intro T q D hx
  obtain ⟨P,C,hc,he,hs⟩ := h.cover q (relabelStableFamily D σ.symm) (stable_undo σ e hx)
  exact ⟨P,fun k => relabelSpan σ (C k),fun k => universal_relabelSpan σ (C k) (hc k),he,hs⟩

theorem Atlas.any (h : Atlas i Y) (j : Fin m ↪ Fin n) :
    ∃ Z : ι → M g n, Atlas j Z := by
  obtain ⟨σ,e⟩ := exists_perm i j
  exact ⟨_,h.relabel σ e⟩

theorem Presented.any (h : Presented i Y) (j : Fin m ↪ Fin n) :
    ∃ Z : ι → M g n, Presented j Z := by
  obtain ⟨σ,e⟩ := exists_perm i j
  exact ⟨_,h.relabel σ e⟩

/-- After taking the full universal curve for the first step, the marking
whose retention suffices may be any one of the ordered sections. -/
theorem from_unmarked_selected (h : 2 < 2 * g) (Y : ι → M g 0)
    [∀ k, LocallyOfFinitePresentation (Y k).ground] (hy : chartAtlas Y)
    (j : Fin 1 ↪ Fin n) :
    ∃ Z : ι → M g n, Atlas j Z ∧
      ∀ {X : Scheme.{0}} [IsLocallyNoetherian X] (s : X ⟶ U)
        (F : StableMarkedCurveFamily X g n), Represents j Z s F := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (j 0).isLt)
  obtain ⟨Z,hZ⟩ := from_unmarked h Y hy hn
  obtain ⟨A,hA⟩ := hZ.any j
  exact ⟨A,hA,fun s F => hA.represents s F (by omega)⟩

end WP.AlgebraicGeometry.MarkedCurves.SelectedChart
