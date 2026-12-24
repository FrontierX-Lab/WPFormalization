import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGeometry.ActualCouplings

/-! Elementary Giry identities used only to identify the literal actual
root/source attachment. No extension or wanted probability law is assumed. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootSourceAttachment
open MeasureTheory

lemma map_bind_eq {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (κ : A → Measure B) (f : B → C)
    (hκ : Measurable κ) (hf : Measurable f) :
    (μ.bind κ).map f=μ.bind (fun a => (κ a).map f) := by
  rw [←Measure.bind_dirac_eq_map _ hf]
  change (μ.bind κ).bind (Measure.dirac ∘ f)=_
  rw [Measure.bind_bind hκ.aemeasurable (Measure.measurable_dirac.comp hf).aemeasurable]
  congr 1
  funext a
  exact Measure.bind_dirac_eq_map _ hf

lemma prod_bind_eq {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (κ : A → Measure B) (ν : Measure C) [SFinite ν]
    (hκ : Measurable κ) :
    (μ.bind κ).prod ν=μ.bind (fun a => (κ a).prod ν) := by
  rw [Measure.prod,Measure.bind_bind hκ.aemeasurable Measurable.map_prodMk_left.aemeasurable]
  simp_rw [Measure.prod]

lemma measurable_prod_measure {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (κ : A → Measure B) (ν : Measure C) [SFinite ν]
    (hκ : Measurable κ) : Measurable (fun a => (κ a).prod ν) := by
  simp_rw [Measure.prod]
  exact Measure.measurable_bind' Measurable.map_prodMk_left |>.comp hκ

end WP.V5.Brownian.BC.RootSourceAttachment
