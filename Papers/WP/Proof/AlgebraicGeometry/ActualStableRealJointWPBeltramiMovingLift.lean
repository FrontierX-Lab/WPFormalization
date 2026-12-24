import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBeltramiPerturbation
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereMarkedControl

/-! Continuous lifting through a punctured-plane covering. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory WP.Analysis.PlanarRegularity Complex
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
namespace WP.Analysis.PlanarRegularity.Beltrami

open Metric
open scoped Real

local notation "𝔻₀" => ball (0 : ℂ) 1
open scoped UpperHalfPlane

theorem moving_lift {X : Type} [TopologicalSpace X] [ContractibleSpace X]
    [LocallyPathConnectedSpace X] (x : X) {p : ℍ → ℂ}
    (hp : IsCoveringMap (rangeFactorization p)) (c : X → ℂ ≃ₜ ℂ)
    (hc : Continuous (fun v : X × ℂ => c v.1 v.2))
    (h₀ : ∀ w, c x w = w) (hs : ∀ y w, w ∉ range p → c y w = w) :
    ∃ j : X → ℍ ≃ₜ ℍ, Continuous (fun v : X × ℍ => j v.1 v.2) ∧
      (∀ u, j x u = u) ∧ (∀ y u, p (j y u) = c y (p u)) ∧
      ∀ u, (∀ y, c y (p u) = p u) → ∀ y, j y u = u := by
  have hm (y : X) (w : ↥(range p)) : c y w ∈ range p := by
    by_contra hn
    exact hn ((c y).injective (hs y _ hn) |>.symm ▸ w.property)
  have hm' (y : X) (w : ↥(range p)) : (c y).symm w ∈ range p := by
    by_contra hn
    have hv := hs y _ hn
    rw [Homeomorph.apply_symm_apply] at hv
    exact hn (hv ▸ w.property)
  let C (y : X) : ↥(range p) ≃ₜ ↥(range p) :=
    ⟨⟨fun w => ⟨c y w, hm y w⟩, fun w => ⟨(c y).symm w, hm' y w⟩,
      fun w => Subtype.ext ((c y).symm_apply_apply w),
      fun w => Subtype.ext ((c y).apply_symm_apply w)⟩,
      ((c y).continuous.comp continuous_subtype_val).subtype_mk _,
      ((c y).symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let q := rangeFactorization p
  let a := UpperHalfPlane.I
  let v (t : X × ℍ) := C t.1 (q t.2)
  have hv : Continuous v :=
    (hc.comp (continuous_fst.prodMk ((continuous_subtype_val.comp hp.continuous).comp
      continuous_snd))).subtype_mk _
  obtain ⟨F, ⟨hf, he⟩, _⟩ := hp.existsUnique_continuousMap_lifts ⟨v, hv⟩ (x, a) a
    (Subtype.ext (h₀ _).symm)
  let J (y : X) (u : ℍ) := F (y, u)
  have hJ (y : X) : Continuous (J y) :=
    F.continuous.comp (continuous_const.prodMk continuous_id)
  have hq (y u) : q (J y u) = C y (q u) := congrFun he (y, u)
  have hi : J x = id := hp.eq_of_comp_eq (hJ x) continuous_id
    (funext fun u => (hq x u).trans (Subtype.ext (h₀ _))) a hf
  have hme (y : X) : ∃ j : ℍ ≃ₜ ℍ, (j : ℍ → ℍ) = J y := by
    have hk := hp.homeomorph_comp (C y)
    obtain ⟨G, ⟨hg, hd⟩, _⟩ := hk.existsUnique_continuousMap_lifts
      ⟨q, hp.continuous⟩ (J y a) a (hq y a).symm
    have hl : G ∘ J y = id := by
      refine hk.eq_of_comp_eq (G.continuous.comp (hJ y)) continuous_id ?_ a hg
      exact funext fun z => (congrFun hd (J y z)).trans (hq y z)
    have hr : J y ∘ G = id := by
      refine hp.eq_of_comp_eq ((hJ y).comp G.continuous) continuous_id ?_ (J y a) (congrArg _ hg)
      exact funext fun z => (hq y (G z)).trans (congrFun hd z)
    exact ⟨⟨⟨J y, G, congrFun hl, congrFun hr⟩, hJ y, G.continuous⟩, rfl⟩
  choose j hj using hme
  simp_rw [← hj] at hi hq
  refine ⟨j, ?_, congrFun hi, fun y u => congrArg Subtype.val (hq y u), ?_⟩
  · simp_rw [hj]
    exact F.continuous
  intro u hu
  have hh : (fun y => j y u) = fun _ => u := by
    refine hp.eq_of_comp_eq ?_ continuous_const
      (funext fun y => (hq y u).trans (Subtype.ext (hu y))) x (congrFun hi u)
    simp_rw [hj]
    exact F.continuous.comp (continuous_id.prodMk continuous_const)
  exact congrFun hh

end WP.Analysis.PlanarRegularity.Beltrami
