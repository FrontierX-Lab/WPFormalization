import Papers.WP.Proof.AlgebraicGeometry.ActualStableSmoothGenusOneEtaleAtlas

/-! Étale configurations on the whole genus-one stack, with exact smooth image. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

local notation "ground" => Spec (CommRingCat.of ℂ)

variable {T S W V : Scheme.{0}} {g n : ℕ} (q : T ⟶ ground) (p : S ⟶ ground)
    (G : StableMarkedCurveFamily T g n) (F : StableMarkedCurveFamily S g n)

namespace MarkedChartSpan

variable {q p G F} (C : MarkedChartSpan q p G F W)

/-- Interchange the two original families without changing the comparison scheme. -/
def flip : MarkedChartSpan p q F G W where
  curve := C.curve
  projection := C.projection
  left := C.right
  right := C.left
  comm := C.comm.symm
  toLeft := C.toRight
  toRight := C.toLeft
  leftCart := C.rightCart
  rightCart := C.leftCart
  marks := C.marks
  section_eq := C.section_eq
  leftMarks := C.rightMarks
  rightMarks := C.leftMarks

theorem universal_flip (hc : C.Universal) : C.flip.Universal := by
  intro U D
  obtain ⟨f, ⟨hl, hr, z, hz, hl', hr'⟩, hu⟩ := hc D.flip
  refine ⟨f, ⟨hr, hl, z, hz, hr', hl'⟩, ?_⟩
  rintro k ⟨hl, hr, w, hw, hl', hr'⟩
  exact hu k ⟨hr, hl, w, hw, hr', hl'⟩

open FreshMark

/-- The universal comparison with a smooth chart is the comparison with the restriction
of the original test family to its smooth open. -/
theorem compare_smooth_restriction [SmoothOfRelativeDimension 1 F.prestable.projection]
    (hc : C.Universal) (D : MarkedChartSpan ((smoothOpen G).ι ≫ q) p
      (cartesianStableFamily G (smoothOpen G).ι) F V) (hd : D.Universal) :
    ∃ k : W ≅ V, k.hom ≫ D.left ≫ (smoothOpen G).ι = C.left := by
  obtain ⟨E, he, _, he'⟩ := universal_over_smoothOpen C.flip (C.universal_flip hc)
  obtain ⟨k, hk, _⟩ := E.flip.exists_iso D (E.universal_flip he) hd
  exact ⟨k, (Category.assoc _ _ _).symm.trans
    ((congrArg (fun u => u ≫ (smoothOpen G).ι) hk).trans he')⟩

end MarkedChartSpan

open FreshMark

/-- For every positive number of ordered markings two original genus-one
families give representable étale charts on the full stable stack. Their union
on any test scheme is precisely the smooth open of the test family. -/
theorem exists_actualStableGenusOneOpenCharts (n : ℕ) (hn : 1 ≤ n) :
    ∃ (B : Bool → Scheme.{0}) (b : ∀ i, B i ⟶ ground)
      (A : ∀ i, StableMarkedCurveFamily (B i) 1 n),
      (∀ i, SmoothOfRelativeDimension 1 (A i).prestable.projection) ∧
      ∀ {R : Scheme.{0}} (r : R ⟶ ground) (D : StableMarkedCurveFamily R 1 n),
        ∃ Y : ∀ i, Over (pullback r (b i)),
          (∀ i, Nonempty ((actualStableChartComparison r (b i) D (A i)).obj.RepresentableBy
            (Y i))) ∧
          (∀ i, Etale ((Y i).hom ≫ pullback.fst r (b i))) ∧
          ∀ x : R, (∃ (i : Bool) (z : (Y i).left),
            ((Y i).hom ≫ pullback.fst r (b i)) z = x) ↔ x ∈ smoothOpen D := by
  obtain ⟨B, b, A, h⟩ := exists_jointSmoothAtlas_genusOne hn
  refine ⟨B, b, A, h.1, ?_⟩
  intro R r D
  let U := smoothOpen D
  let : ∀ i, SmoothOfRelativeDimension 1 (A i).prestable.projection := h.1
  obtain ⟨X, C, hc, he, hs⟩ := h.2 (U.ι ≫ r) (cartesianStableFamily D U.ι) (smoothOpen_smooth D)
  choose Y hy using fun i => exists_actualStableChartPullback r (b i) D (A i) (by omega)
  let E (i : Bool) := (hy i).1.some
  let P (i : Bool) := MarkedChartSpan.represented (E i)
  choose k hk using fun i => (P i).compare_smooth_restriction
    (MarkedChartSpan.represented_universal (E i)) (C i) (hc i)
  have ht (i : Bool) : (k i).hom ≫ (C i).left ≫ U.ι = (Y i).hom ≫ pullback.fst r (b i) :=
    hk i
  refine ⟨Y, fun i => ⟨E i⟩, ?_, ?_⟩
  · intro i
    rw [← ht]
    have := he i
    infer_instance
  intro x
  constructor
  · rintro ⟨i, z, rfl⟩
    rw [← ht]
    exact ((C i).left ((k i).hom z)).property
  intro hx
  obtain ⟨i, z, hz⟩ := hs ⟨x, hx⟩
  refine ⟨i, (k i).inv z, ?_⟩
  rw [← ht, ← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc, Scheme.Hom.comp_apply, hz]
  rfl

end WP.AlgebraicGeometry.MarkedCurves
