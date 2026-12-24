import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionImmersion

/-! Detection of a nonconstant infinitesimal position by a local étale coordinate. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Position

open Jet (D red)

variable {S T U W : Scheme.{0}} [IsAffine W] [IsAffine U]

theorem immersed_chart (p : W ⟶ S) (j : T ⟶ S) [IsClosedImmersion j]
    (u : U ⟶ T) [IsOpenImmersion u] (q : T ⟶ k)
    {a : Model 1 → Point W} (ha : AnalyticPoints a 0)
    (h : ∀ᶠ z in 𝓝 0, ∃ b : Point T, a z ≫ p = b ≫ j ∧ b ≫ q = 𝟙 _)
    (A : LocalChart (u ≫ q) 1) {w : Model 1} (hw : w ∈ A.domain)
    (hy : a 0 ≫ p = A.point w ≫ u ≫ j)
    (hn : ∃ v, Jet.point ha v ≫ p ≠ Jet.base ≫ a 0 ≫ p) :
    ∃ f : Model 1 → Model 1, AnalyticAt ℂ f 0 ∧ f 0 = w ∧ fderiv ℂ f 0 ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, f t ∈ A.domain ∧ a t ≫ p = A.point (f t) ≫ u ≫ j := by
  obtain ⟨V,hV,l,r,b,hl,hb,hb'⟩ := immersed_lift p j u ha
    (h.mono fun _ ⟨b,hb,_⟩ => ⟨b,hb⟩) _ hy
  let c := fun z => b z ≫ r
  have hc : AnalyticPoints c 0 := hb.comp r
  have he : ∀ᶠ z in 𝓝 0, a z ≫ p = c z ≫ u ≫ j := by
    filter_upwards [hb'] with z hz
    rw [← hz,Category.assoc,hl,← Category.assoc]
  have hg : ∀ᶠ z in 𝓝 0, c z ≫ u ≫ q = 𝟙 _ := by
    filter_upwards [he,h] with z hz hz'
    obtain ⟨d,hd,hd'⟩ := hz'
    have hm : c z ≫ u = d := (cancel_mono j).mp ((Category.assoc _ _ _).trans
      (hz.symm.trans hd))
    rw [← Category.assoc,hm,hd']
  have h₀ : c 0 = A.point w := (cancel_mono (u ≫ j)).mp (he.self_of_nhds.symm.trans hy)
  let f := fun z => A.read (c z)
  have hf := A.read_analytic hc
  have hf₀ : f 0 = w := by rw [show f 0 = A.read (c 0) from rfl,h₀,A.read_point hw]
  have hr := A.recovers hc hg hw h₀
  refine ⟨f,hf,hf₀,?_,?_⟩
  · intro h₁
    obtain ⟨v,hv⟩ := hn
    have h₂ := Jet.push hb (A.analytic _ hw) r f hf.differentiableAt hf₀
      (hr.mono fun _ hz => hz.2) v
    rw [h₁,show (0 : Model 1 →L[ℂ] Model 1) v = 0 from rfl,Jet.point_zero] at h₂
    apply hv
    rw [← Jet.point_comp hb ha l hb' v,Category.assoc,hl,← Category.assoc,h₂,hy,Category.assoc]
  filter_upwards [he,hr] with z hz hz'
  exact ⟨hz'.1,hz.trans (congrArg (· ≫ u ≫ j) hz'.2)⟩

end Position


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
