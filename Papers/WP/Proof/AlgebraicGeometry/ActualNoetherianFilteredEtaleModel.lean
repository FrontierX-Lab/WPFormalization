import Papers.WP.Proof.AlgebraicGeometry.ActualStandardChartCoefficientDescent
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.RingTheory.Noetherian.Basic

/-! Étale affine models along filtered Noetherian ground rings.
A later stage factors through the actual image of a chosen earlier stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {I : Type} [Category.{0} I] [IsFiltered I]
  (D : I ⥤ CommRingCat.{0}) (c : Cocone D) (hc : IsColimit c)

/-- The actual image of an earlier ground ring in the limit ring. -/
def actualFilteredStageRange (i : I) : Subalgebra ℤ c.pt := (c.ι.app i).hom.toIntAlgHom.range

include hc

/-- A finite subset of the actual limit ring lifts to the image of one
filtered stage. -/
theorem actualFilteredStageRange_covers (s : Finset c.pt) :
    ∃ i : I, ∀ x ∈ s, x ∈ actualFilteredStageRange D c i := by
  classical
  let hc' := isColimitOfPreserves (forget CommRingCat) hc
  choose j x hx using fun a : s ↦ Types.jointly_surjective_of_isColimit hc' (a : c.pt)
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  refine ⟨k, fun a ha ↦ ?_⟩
  let a' : s := ⟨a, ha⟩
  obtain ⟨u⟩ := hk (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, rfl⟩)
  refine ⟨D.map u (x a'), ?_⟩
  have h := congrArg (fun f : D.obj (j a') ⟶ c.pt ↦ f (x a')) (c.w u)
  exact h.trans (hx a')

set_option maxHeartbeats 700000 in
-- The proof factors the actual stage map through the finitely generated kernel.
/-- The kernel of a Noetherian coefficient stage in the limit vanishes
already at a later stage, so that stage map factors through the actual
image subalgebra and recovers its inclusion into the limit. -/
theorem exists_actualFilteredStageRangeFactorization (i : I) [IsNoetherianRing (D.obj i)] :
    ∃ (k : I) (u : i ⟶ k) (v : actualFilteredStageRange D c i →+* D.obj k),
      v.comp (c.ι.app i).hom.toIntAlgHom.rangeRestrict.toRingHom = (D.map u).hom ∧
      (c.ι.app k).hom.comp v = (actualFilteredStageRange D c i).val.toRingHom := by
  classical
  let f := (c.ι.app i).hom
  let P := RingHom.ker f
  have hFG : P.FG := IsNoetherian.noetherian P
  obtain ⟨s, hs⟩ := hFG
  let hc' := isColimitOfPreserves (forget CommRingCat) hc
  have hZero (a : s) : ∃ (k : I) (u : i ⟶ k), D.map u a = 0 := by
    have hx : f a = 0 := by
      change a.1 ∈ P
      rw [← hs]
      exact Ideal.subset_span a.2
    have h : f a = f 0 := hx.trans f.map_zero.symm
    obtain ⟨k, u, hu⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc' (a : D.obj i) 0).mp h
    exact ⟨k, u, hu.trans (D.map u).hom.map_zero⟩
  choose k u hu using hZero
  obtain ⟨e⟩ := IsFiltered.cocone_nonempty (WidePushoutShape.wideSpan i k u)
  let v := e.ι.app none
  let g := (D.map v).hom
  have hKer : P ≤ RingHom.ker g := by
    rw [← hs, Ideal.span_le]
    intro a ha
    let a' : s := ⟨a, ha⟩
    have he := e.w (WidePushoutShape.Hom.init a')
    change u a' ≫ e.ι.app (some a') = v at he
    change g a = 0
    change D.map v a = 0
    rw [← he, D.map_comp, CommRingCat.comp_apply]
    change D.map (e.ι.app (some a')) (D.map (u a') (a' : D.obj i)) = 0
    rw [hu]
    exact (D.map (e.ι.app (some a'))).hom.map_zero
  let f' := f.toIntAlgHom.rangeRestrict.toRingHom
  have hLift : RingHom.ker f' ≤ RingHom.ker g := by
    intro x hx
    apply hKer
    exact congrArg Subtype.val (RingHom.mem_ker.mp hx)
  let w := RingHom.liftOfSurjective f' f.toIntAlgHom.rangeRestrict_surjective ⟨g, hLift⟩
  have hW : w.comp f' = g := RingHom.liftOfSurjective_comp ..
  refine ⟨e.pt, v, w, hW, ?_⟩
  ext b
  obtain ⟨a, rfl⟩ := f.toIntAlgHom.rangeRestrict_surjective b
  change (c.ι.app e.pt) (w (f' a)) = f a
  rw [← RingHom.comp_apply, hW]
  exact congrArg (fun k : D.obj i ⟶ c.pt ↦ k a) (c.w v)

/-- An actual affine étale algebra over the filtered limit of the
Noetherian stages is an exact scalar extension from one of those stages. -/
theorem exists_actualEtaleAlgebraModel_over_noetherianFilteredStages
    [∀ i, IsNoetherianRing (D.obj i)]
    (B : Type) [CommRing B] [Algebra c.pt B] [Algebra.Etale c.pt B] :
    ∃ (i : I) (B₀ : Type) (_ : CommRing B₀) (_ : Algebra (D.obj i) B₀),
      Algebra.Etale (D.obj i) B₀ ∧
        let _ : Algebra (D.obj i) c.pt := (c.ι.app i).hom.toAlgebra
        Nonempty (c.pt ⊗[D.obj i] B₀ ≃ₐ[c.pt] B) := by
  obtain ⟨i, E, _, _, hEtale, ⟨e⟩⟩ :=
    exists_actualEtaleModel_over_coveringSubalgebras (actualFilteredStageRange D c)
      (actualFilteredStageRange_covers D c hc) (B := B)
  obtain ⟨k, _, v, _, hv⟩ := exists_actualFilteredStageRangeFactorization D c hc i
  let C := actualFilteredStageRange D c i
  let _ : Algebra C (D.obj k) := v.toAlgebra
  let _ : Algebra (D.obj k) c.pt := (c.ι.app k).hom.toAlgebra
  let _ : IsScalarTower C (D.obj k) c.pt := IsScalarTower.of_algebraMap_eq' hv.symm
  let _ : Algebra.Etale C E := hEtale
  exact ⟨k, (D.obj k) ⊗[C] E, inferInstance, inferInstance, inferInstance,
    ⟨(Algebra.TensorProduct.cancelBaseChange C (D.obj k) c.pt c.pt E).trans e⟩⟩

end WP.AlgebraicGeometry.MarkedCurves
