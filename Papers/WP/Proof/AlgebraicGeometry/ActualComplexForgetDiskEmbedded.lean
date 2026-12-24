import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchLocalParameters

/-! An embedded disk has a nonzero derivative in any total-space chart. -/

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

open Metric

namespace Disk

variable {X T U : Scheme.{0}} {p : X ⟶ k} (D : Disk p)
    (i : X ⟶ T) [Mono i] {q : T ⟶ k} (h : i ≫ q = p)
    [IsAffine U] (u : U ⟶ T) [IsOpenImmersion u] (A : LocalChart (u ≫ q) d)
    {x : ℂ} {w : Model d}

include h in
theorem embedded (hx : x ∈ closedBall (0 : ℂ) D.r) (hw : w ∈ A.domain)
    (he : D.point x ≫ i = A.point w ≫ u) :
    ∃ f : Model 1 → Model d, AnalyticAt ℂ f (D.coord x) ∧ f (D.coord x) = w ∧
      fderiv ℂ f (D.coord x) (fun _ => 1) ≠ 0 ∧ ∀ᶠ t in 𝓝 (D.coord x),
        f t ∈ A.domain ∧ A.point (f t) ≫ u = D.A.point t ≫ D.j ≫ i := by
  have hi : D.coord x ∈ D.A.domain := D.inside _ hx
  have ha := D.A.analytic _ hi
  have he' : D.A.point (D.coord x) ≫ D.j ≫ i = A.point w ≫ u := by
    rw [← Category.assoc]
    exact he
  obtain ⟨V,hV,l,r,b,hl,hb,hb'⟩ := Position.immersed_lift (D.j ≫ i) (𝟙 _) u ha
    (Eventually.of_forall fun _ => ⟨_,(Category.comp_id _).symm⟩)
    (A.point w) (by rw [Category.comp_id]; exact he')
  rw [Category.comp_id] at hl
  let a := fun t => b t ≫ r
  have hm : ∀ᶠ t in 𝓝 (D.coord x), a t ≫ u = D.A.point t ≫ D.j ≫ i := by
    filter_upwards [hb'] with t ht
    rw [show a t = b t ≫ r from rfl,Category.assoc,← hl,← Category.assoc,ht]
  have hg : ∀ᶠ t in 𝓝 (D.coord x), a t ≫ u ≫ q = 𝟙 _ := by
    filter_upwards [hm,D.A.isOpen.eventually_mem hi] with t ht hu
    rw [← Category.assoc,ht,Category.assoc,Category.assoc,h]
    exact D.A.ground_eq hu
  have h₀ : a (D.coord x) = A.point w :=
    (cancel_mono u).mp (hm.self_of_nhds.trans he')
  let f := A.read ∘ a
  have hb₀ : AnalyticPoints a (D.coord x) := hb.comp r
  have hf : AnalyticAt ℂ f (D.coord x) := A.read_analytic hb₀
  have hf₀ : f (D.coord x) = w := by
    rw [show f = A.read ∘ a from rfl,Function.comp_apply,h₀,A.read_point hw]
  have hr := A.recovers hb₀ hg hw h₀
  refine ⟨f,hf,hf₀,?_,?_⟩
  · intro hn
    let v : Model 1 := fun _ => 1
    have hp := Jet.push hb (A.analytic _ hw) r f hf.differentiableAt hf₀
      (hr.mono fun _ ht => ht.2) v
    rw [show fderiv ℂ f (D.coord x) v = 0 from hn,Jet.point_zero] at hp
    have hh : Jet.point ha v = Jet.point ha 0 := by
      apply (cancel_mono (D.j ≫ i)).mp
      rw [← Jet.point_comp hb ha l hb' v,Category.assoc,hl,← Category.assoc,hp,
        Jet.point_zero,Category.assoc,Category.assoc,he']
    have hh' := Jet.zero_direction ha v D.A.projection id
      ((D.A.isOpen.eventually_mem hi).mono fun t ht => D.A.section_eq _ ht)
      differentiableAt_id (by rw [hh,Jet.point_zero,Category.assoc,D.A.section_eq _ hi]; rfl)
    rw [fderiv_id] at hh'
    exact one_ne_zero (congrFun hh' 0 : (1 : ℂ) = 0)
  filter_upwards [hr,hm] with t ht h'
  exact ⟨ht.1,(congrArg (· ≫ u) ht.2.symm).trans h'⟩
end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
