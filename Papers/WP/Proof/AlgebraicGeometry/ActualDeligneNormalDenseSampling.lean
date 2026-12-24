import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDenseChartSequence

/-! A continuous comparison of determinant frames can be tested on smooth curves. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open ComplexEtale Filter
open scoped _root_.Topology
local notation:max "pt " R:max => Spec (CommRingCat.of R)
namespace Normal
variable {X : Scheme.{0}} {d : ℕ}
private theorem finite_fibres [IsAffine X] (q : X ⟶ Space d) [Etale q] :
    LocallyQuasiFinite q := by
  let A := MvPolynomial (Fin d) ℂ
  let B := Γ(X, ⊤)
  let _ : Algebra A B := (Spec.preimage (X.isoSpec.inv ≫ q)).hom.toAlgebra
  have he : X.isoSpec.inv ≫ q = Spec.algebraMap A B := (Spec.map_preimage _).symm
  have ht : Etale (Spec.algebraMap A B) := by
    rw [← he]
    infer_instance
  let _ : Algebra.Etale A B := RingHom.etale_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @Etale)).mp ht)
  have hq : LocallyQuasiFinite (Spec.algebraMap A B) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyQuasiFinite)).mpr
      (RingHom.quasiFinite_algebraMap.mpr inferInstance)
  rw [← he] at hq
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @LocallyQuasiFinite)
    X.isoSpec.inv q).mp hq


def Samples (D : Set (Model d)) (P : Model d → Prop) :=
  ∀ z ∈ D, ∃ m : ℕ → Model d, (∀ i, P (m i)) ∧ Tendsto m atTop (𝓝 z)

theorem sample [IsAffine X] {p : X ⟶ pt ℂ} (C : LocalChart p d)
    (U : X.Opens) (hU : Dense (U : Set X)) :
    Samples C.domain (fun z => C.point z (IsLocalRing.closedPoint ℂ) ∈ U) := by
  intro x hx
  let _ := C.etale
  let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian C.projection
  let _ : IsNoetherian X := ⟨⟩
  let _ := finite_fibres C.projection
  obtain ⟨V,ho,hv,he⟩ := open_under_dense C.projection U hU
  have hd := dense_parameters ho ⟨_,hv⟩
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (hd.open_subset_closure_inter C.isOpen hx)
  refine ⟨u,?_,ht⟩
  intro i
  apply he
  change (C.point (u i) ≫ C.projection) (IsLocalRing.closedPoint ℂ) ∈ V
  rw [C.section_eq (u i) (hu i).1]
  exact (hu i).2

theorem Samples.eq {D : Set (Model d)} {P : Model d → Prop}
    (h : Samples D P) {x : Model d} (hx : x ∈ D)
    {f g : Model d → ℂ} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (he : ∀ᶠ z in 𝓝 x, P z → f z = g z) : f x = g x := by
  obtain ⟨u,hu,ht⟩ := h x hx
  apply tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp ht) (hg.tendsto.comp ht)
  filter_upwards [ht.eventually he] with i hi
  exact hi (hu i)

theorem Samples.glue {D : Set (Model d)} {P : Model d → Prop}
    (h : Samples D P) (hD : IsOpen D) (Q : Model d → ℂˣ → Prop)
    (hq : ∀ z b c, Q z b → Q z c → b = c)
    (hl : ∀ z ∈ D, ∃ b : Model d → ℂˣ, AnalyticAt ℂ (fun t => (b t).val) z ∧
      ∀ᶠ t in 𝓝 z, P t → Q t (b t)) :
    ∃ f : Model d → ℂˣ, AnalyticOnNhd ℂ (fun z => (f z).val) D ∧
      ∀ z ∈ D, P z → Q z (f z) := by
  classical
  choose b hb using hl
  let f (z : Model d) := if hz : z ∈ D then b z hz z else 1
  refine ⟨f,?_,?_⟩
  · intro z hz
    apply (hb z hz).1.congr
    filter_upwards [hD.mem_nhds hz, (hb z hz).1.eventually_analyticAt,
      eventually_eventually_nhds.mpr (hb z hz).2] with t ht ha hp
    have he := h.eq ht ha.continuousAt (hb t ht).1.continuousAt (by
      filter_upwards [hp, (hb t ht).2] with u hu hu' hpu
      exact congrArg Units.val (hq u _ _ (hu hpu) (hu' hpu)))
    simpa only [f,dite_eq_left ht] using he
  intro z hz
  simpa only [f,dite_eq_left hz] using (hb z hz).2.self_of_nhds

end Normal

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained
