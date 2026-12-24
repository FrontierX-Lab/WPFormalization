import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckExchange
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDivisionUnit

/-! Simple local divisors on a normal crossing chart are single coordinate factors. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.NodeAlgebra
open WP.AlgebraicGeometry.UniversalSmoothing WP.AlgebraicGeometry.UniversalSmoothing.NodeTensor
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing

open Forget.Fibre.Jet Polynomial PencilSlice
local notation "k" => Spec (CommRingCat.of ℂ)

open Filter Forget.Fibre StableMarkedFamilyOver
open scoped _root_.Topology


variable {d : ℕ} {f : Model d → ℂ}

theorem select_axis {I : Type} (e : I ↪ Fin d)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) {v : Model d} (hv : fderiv ℂ f 0 v ≠ 0)
    (hn : ∀ᶠ z in 𝓝 0, f z = 0 → ∃ l, z (e l) = 0) :
    ∃ l : I, ∃ u : Model d → ℂ, AnalyticAt ℂ u 0 ∧ u 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, f z = z (e l) * u z := by
  obtain ⟨j,hj⟩ := partial_ne hv
  obtain ⟨g,hg₀,hg,he⟩ := exchange_coord j hf h0 hj
  let b : Model d → Model d := fun z => Function.update z j 0
  have cb : Continuous b := continuous_id.update j continuous_const
  have hb : b 0 = 0 := Function.update_eq_self j (0 : Model d)
  have tb : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [hb] using cb.tendsto 0
  have tg : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [hg₀] using hg.continuousAt.tendsto
  let S := Set.univ.pi fun _ : Fin d => {(0 : ℂ)}ᶜ
  have hS (a : Model d) : ∃ᶠ z in 𝓝 a, z ∈ S :=
    mem_closure_iff_frequently.mp ((dense_pi Set.univ (fun _ _ => dense_compl_singleton _)) a)
  have hall : ∀ᶠ z in 𝓝 (0 : Model d), z ∈ S → (∃ l, e l = j) ∧ f (b z) = 0 := by
    filter_upwards [tb.eventually he,(tg.comp tb).eventually hn] with z hz hz' h
    have he' : f (g (b z)) = 0 := hz.1.trans (Function.update_self ..)
    obtain ⟨l,hl⟩ := hz' he'
    change g (b z) (e l) = 0 at hl
    have hlj : e l = j := by
      by_contra hne
      exact (h (e l) (Set.mem_univ _)) (((hz.2 (e l) hne).trans
        (Function.update_of_ne hne 0 z)).symm.trans hl)
    have hgb : g (b z) = b z := by
      funext i
      by_cases hi : i = j
      · rw [hi,← hlj,hl,hlj]
        exact (Function.update_self j (0 : ℂ) z).symm
      exact hz.2 i hi
    exact ⟨⟨l,hlj⟩,hgb ▸ he'⟩
  obtain ⟨z,hz,hz'⟩ := ((hS 0).and_eventually hall).exists
  obtain ⟨l,hl⟩ := (hz' hz).1
  let p : Model d →L[ℂ] ℂ := ContinuousLinearMap.proj j
  have hp : fderiv ℂ p 0 ≠ 0 := by
    rw [p.hasFDerivAt.fderiv]
    intro h
    have h₁ := DFunLike.congr_fun h (Pi.single j 1)
    simp [p] at h₁
  refine ⟨l,?_⟩
  rw [hl]
  apply Forget.Fibre.Division.unit hf (p.analyticAt _) (map_zero p) hp
  · exact fun h => hv (by rw [h]; rfl)
  filter_upwards [eventually_eventually_nhds.mpr hall,
    tb.eventually hf.eventually_analyticAt] with y hy hy' he'
  have hby : b y = y := by
    unfold b
    change y j = 0 at he'
    rw [← he',Function.update_eq_self]
  by_contra hn'
  have hne : (f ∘ b) y ≠ 0 := by rw [Function.comp_apply,hby]; exact hn'
  obtain ⟨w,hw,hw',hw''⟩ := ((hS y).and_eventually
    (hy.and ((hy'.continuousAt.comp cb.continuousAt).eventually_ne hne))).exists
  exact hw'' (hw' hw).2

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Smoothing
