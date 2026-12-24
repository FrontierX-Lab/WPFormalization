import Papers.WP.Proof.AlgebraicGeometry.ActualContractionCechComparison
import Papers.WP.Proof.AlgebraicGeometry.ActualContractionZariskiAcyclicCover

/-! The actual proper contraction preserves native structural H¹ through
an original affine étale acyclic cover. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Set
open WP.AlgebraicGeometry.ProjectiveH1 WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves

/-- Native structure H¹ of the original proper target agrees with native
structure H¹ of the actual proper contraction over the same coefficients. -/
def actualContractionNativeH1Equiv {E X : Scheme.{0}} {R : Type} [CommRing R]
    (c : E ⟶ X) (f : X ⟶ Spec (CommRingCat.of R)) [IsProper c] [IsProper f]
    (H : ∀ x : X, ∃ (A : Scheme.{0}) (a : A ⟶ X) (z : A),
      a z = x ∧ IsAffine A ∧ Etale a ∧ ActualContractionAcyclicChart c a) :
    nativeAffineStructureCohomology f 1 ≃ₗ[R] nativeAffineStructureCohomology (c ≫ f) 1 := by
  classical
  letI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  letI : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  choose U hx hU using exists_actualContractionAcyclicAffineOpen_at c f H
  have hCov : (univ : Set X) ⊆ ⋃ x : X, (U x : Set X) := fun x _ => mem_iUnion.mpr ⟨x, hx x⟩
  let hFinite := isCompact_univ.elim_finite_subcover (fun x : X => (U x : Set X))
    (fun x => (U x).isOpen) hCov
  let T := Classical.choose hFinite
  have hT := Classical.choose_spec hFinite
  let n := Fintype.card ↥T
  let e := (Fintype.equivFin ↥T).symm
  let V (j : Fin n) := U (e j).1
  have hV (j : Fin n) : ActualContractionAcyclicAffineOpen c (V j) := hU (e j).1
  have hVcov : iSup V = ⊤ := by
    apply top_unique
    intro x hx'
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hT hx')
    obtain ⟨hiT, hiU⟩ := mem_iUnion.mp hi
    exact Opens.mem_iSup.mpr ⟨e.symm ⟨i, hiT⟩, by simpa [V] using hiU⟩
  let W (j : Fin n) := c ⁻¹ᵁ V j
  have hWcov : iSup W = ⊤ := by
    change (⨆ j, (Opens.map c.base).obj (V j)) = ⊤
    exact (Opens.map_iSup c.base V).symm.trans (by rw [hVcov, Opens.map_top])
  have hPair (j k : Fin n) : ActualContractionAcyclicAffineOpen c (V j ⊓ V k) :=
    (hV j).mono_affine inf_le_left ((hV j).1.inf (hV k).1)
  have hTriple (j k l : Fin n) : ActualContractionAcyclicAffineOpen c (CechTripleOpen V j k l) :=
    (hPair j k).mono_affine inf_le_left ((hPair j k).1.inf (hV l).1)
  letI (j : Fin n) : IsIso (c.app (V j)) := (hV j).cohomology.1
  letI (j k : Fin n) : IsIso (c.app (V j ⊓ V k)) := (hPair j k).cohomology.1
  letI (j k l : Fin n) : IsIso (c.app (CechTripleOpen V j k l)) := (hTriple j k l).cohomology.1
  let E₀ := finiteAffineOpensCechEquivNativeH1 f V (fun j => (hV j).1) hVcov
  let E₁ := actualContractionCechH1Equiv c f V
  let E₂ := actualAcyclicCoverCechLinearEquivStructureH1 (c ≫ f) W (fun j => (hV j).cohomology.2) hWcov
  exact E₀.symm.trans (E₁.trans E₂)

end WP.AlgebraicGeometry.MarkedCurves
