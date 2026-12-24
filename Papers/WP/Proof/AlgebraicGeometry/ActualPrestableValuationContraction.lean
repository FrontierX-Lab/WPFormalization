import Papers.WP.Proof.AlgebraicGeometry.ActualValuationForgetAll
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableValuationStableMarking
import Papers.WP.Proof.AlgebraicGeometry.ActualPrestableModelImageDescent

/-! Contraction of an unmarked prestable valuation model with stable generic fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract

open TopologicalSpace WP.Geometry WP.Geometry.ComponentStability
open SepTree.Cutting

local notation:max "pt " R:max => Spec (CommRingCat.of R)


variable {V : Type} [CommRing V] [IsDomain V] [ValuationRing V] [Algebra ℂ V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] [IsAlgClosed K]
    {g : ℕ}
local notation "η" => Spec.algebraMap V K

variable {N : Scheme.{0}} (π : N ⟶ pt V) [Flat π] [IsProper π] [LocallyOfFinitePresentation π]
    [GeometricallyReduced π]
    (hf : ∀ (L : Type) [Field L] (w : pt L ⟶ pt V),
      Nonempty (PrestableFieldFibre (pullback.snd π w) g))

def prestable : PointedPrestableFamily (pt V) g 0 where
  curve := N
  projection := π
  proper := inferInstance
  flat := inferInstance
  lfp := inferInstance
  connected := by
    constructor
    intro L _ w U a b H
    let P := (hf L w).some
    let _ := actualPrestableFieldFibre_nonempty P
    exact H.isoPullback.hom.homeomorph.connectedSpace_iff.mpr
      (actualFieldScheme_connected_of_groundConstants_surjective _ P.constants.surjective)
  reduced := inferInstance
  geometricFibres := fun L _ w => (hf L w).some
  marks := Fin.elim0
  section_eq := fun t => Fin.elim0 t
  disjoint := fun t => Fin.elim0 t
  smoothMarks := fun t => Fin.elim0 t


/-- All contractions are performed over the same valuation ring. Their composite
preserves the given generic curve and is surjective on the original total space. -/
theorem contract (h : 2 < 2 * g) (F : StableMarkedCurveFamily (pt K) g 0)
    {N : Scheme.{0}} (π : N ⟶ pt V) [Flat π] [IsProper π] [LocallyOfFinitePresentation π]
    [GeometricallyReduced π] (i : F.prestable.curve ⟶ N)
    (hi : IsPullback i F.prestable.projection π (η))
    (hf : ∀ (L : Type) [Field L] (w : pt L ⟶ pt V),
      Nonempty (PrestableFieldFibre (pullback.snd π w) g)) :
    ∃ (D : StableMarkedCurveFamily (pt V) g 0) (c : N ⟶ D.prestable.curve),
      Surjective c ∧ c ≫ D.prestable.projection = π ∧
      IsPullback (i ≫ c) F.prestable.projection D.prestable.projection (η) := by
  let G := prestable π hf
  obtain ⟨m,A,e,_,he,_⟩ := PrestableLog.Auxiliary.stabilize K G
  have H : IsPullback e.hom π A.prestable.projection (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨he.trans (Category.comp_id _).symm⟩
  have hA := hi.paste_horiz H
  rw [Category.comp_id] at hA
  obtain ⟨D,c,_,hc,hc'⟩ := strip K h F A (i ≫ e.hom) hA
  exact ⟨D,e.hom ≫ c,inferInstance,by rw [Category.assoc,hc]; exact he,
    by rw [← Category.assoc]; exact hc'⟩

/-- A prestable extension suffices for the actual stable valuative criterion. -/
theorem model (h : 2 < 2 * g) (F : StableMarkedCurveFamily (pt K) g 0)
    {N : Scheme.{0}} (π : N ⟶ pt V) [Flat π] [IsProper π] [LocallyOfFinitePresentation π]
    [GeometricallyReduced π] (i : F.prestable.curve ⟶ N)
    (hi : IsPullback i F.prestable.projection π (η))
    (hf : ∀ (L : Type) [Field L] (w : pt L ⟶ pt V),
      Nonempty (PrestableFieldFibre (pullback.snd π w) g)) : SepTree.Attach.ModelExists V F := by
  obtain ⟨D,_,_,_,hc⟩ := contract h F π i hi hf
  let e : F ⟶ cartesianStableFamily D (η) :=
    ⟨hc.isoPullback,hc.isoPullback_hom_snd,fun t => Fin.elim0 t⟩
  exact ⟨D,⟨e⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Contract
