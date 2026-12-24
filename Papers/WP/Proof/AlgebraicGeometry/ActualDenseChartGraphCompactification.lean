import Papers.WP.Proof.AlgebraicGeometry.ActualDenseChartGraphAmbientImmersion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! The actual dense graph closure maps quasi-finitely to its product of
proper chart ambients. Its relative normalization supplies the open
compactification used for finite-stage properness. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X P S : Scheme.{0}} (g : X ⟶ S) (p : P ⟶ S)
  (U : X.Opens) (a : U.toScheme ⟶ P) (ha : U.ι ≫ g = a ≫ p)
  (C : X.OpenCover.{0})
  {Q : C.I₀ → Scheme.{0}} (s : ∀ i, Q i ⟶ S) (b : ∀ i, C.X i ⟶ Q i)
  (r : ∀ i, P ⟶ Q i) (e : ∀ i, U.toScheme ⟶ C.X i)

private abbrev graph := pullback.lift U.ι a ha
private abbrev cl := actualDenseChartGraphClosure g p U a ha
private abbrev pr := actualDenseChartGraphClosure_projection g p U a ha
private abbrev amb := actualDenseChartGraphClosure_ambient g p U a ha

/-- The projection to the product ambient is locally quasi-finite on
the whole actual graph closure. -/
theorem actualDenseChartGraphClosure_ambient_locallyQuasiFinite
    [QuasiCompact (graph g p U a ha)]
    [∀ i, IsSeparated (s i)] [∀ i, IsOpenImmersion (b i)]
    (he : ∀ i, e i ≫ C.f i = U.ι)
    (hb : ∀ i, b i ≫ s i = C.f i ≫ g)
    (hr : ∀ i, r i ≫ s i = p)
    (h : ∀ i, a ≫ r i = e i ≫ b i) :
    LocallyQuasiFinite (amb g p U a ha) := by
  let D : (cl g p U a ha).OpenCover := C.pullback₂ (pr g p U a ha)
  apply IsZariskiLocalAtSource.of_openCover (P := @LocallyQuasiFinite) D
  intro i
  change LocallyQuasiFinite (pullback.snd (C.f i) (pr g p U a ha) ≫ amb g p U a ha)
  have _ : IsImmersion (pullback.snd (C.f i) (pr g p U a ha) ≫ amb g p U a ha) :=
    actualDenseChartGraphClosure_ambient_isImmersion_on_chart
      g p U a ha (C.f i) (e i) (he i) (b i) (r i) (s i) (hb i) (hr i) (h i)
  infer_instance

/-- The actual proper surjective dense graph modification embeds openly
into a quasi-compact separated universally closed scheme over the base. -/
theorem exists_actualDenseChartGraph_compactification
    [IsProper p] [QuasiCompact g] [IsSeparated g] [LocallyOfFiniteType g]
    [QuasiCompact (graph g p U a ha)]
    [∀ i, IsSeparated (s i)] [∀ i, IsOpenImmersion (b i)]
    (hD : Dense (U : Set X))
    (he : ∀ i, e i ≫ C.f i = U.ι)
    (hb : ∀ i, b i ≫ s i = C.f i ≫ g)
    (hr : ∀ i, r i ≫ s i = p)
    (h : ∀ i, a ≫ r i = e i ≫ b i) :
    ∃ (Y Z : Scheme.{0}) (q : Y ⟶ X) (i : Y ⟶ Z) (pZ : Z ⟶ S),
      IsProper q ∧ Surjective q ∧ IsOpenImmersion i ∧
      QuasiCompact pZ ∧ IsSeparated pZ ∧ UniversallyClosed pZ ∧ i ≫ pZ = q ≫ g := by
  let f := amb g p U a ha
  have _ : QuasiCompact f :=
    inferInstanceAs (QuasiCompact ((graph g p U a ha).imageι ≫ pullback.snd g p))
  have _ : IsSeparated f :=
    inferInstanceAs (IsSeparated ((graph g p U a ha).imageι ≫ pullback.snd g p))
  have _ : LocallyOfFiniteType f :=
    inferInstanceAs (LocallyOfFiniteType ((graph g p U a ha).imageι ≫ pullback.snd g p))
  have _ : LocallyQuasiFinite f :=
    actualDenseChartGraphClosure_ambient_locallyQuasiFinite g p U a ha C s b r e he hb hr h
  let pZ := f.fromNormalization ≫ p
  refine ⟨cl g p U a ha, f.normalization, pr g p U a ha, f.toNormalization, pZ,
    inferInstance, actualDenseChartGraphClosure_projection_surjective g p U a ha hD,
    inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [show pZ = f.fromNormalization ≫ p from rfl, f.toNormalization_fromNormalization_assoc]
  exact (actualDenseChartGraphClosure_ground g p U a ha).symm

end WP.AlgebraicGeometry.MarkedCurves
