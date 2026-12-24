import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskFunction

/-! An affine open about a disk centre detects its nonzero tangent. -/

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

variable {X : Scheme.{0}} {p : X ⟶ k} (D : Disk p) {x : ℂ} {U V : X.Opens}


theorem lift_tangent [IsAffine U] (hx : x ∈ closedBall (0 : ℂ) D.r)
    (h : ⊤ ≤ D.point x ⁻¹ᵁ U) :
    ∃ (b : Model 1 → Point U) (a : AnalyticPoints b (D.coord x)),
      (∀ᶠ z in 𝓝 x, b (D.coord z) ≫ U.ι = D.point z) ∧
      Jet.point a (fun _ => 1) ≠ Jet.point a 0 := by
  have hs : Set.range (D.point x) ⊆ Set.range U.ι := by
    rw [U.range_ι]
    rintro _ ⟨t,rfl⟩
    exact h (show t ∈ (⊤ : (k).Opens) from trivial)
  let y := IsOpenImmersion.lift U.ι (D.point x) hs
  have hy : D.A.point (D.coord x) ≫ D.j = y ≫ U.ι ≫ 𝟙 _ := by
    rw [Category.comp_id,IsOpenImmersion.lift_fac]
    rfl
  obtain ⟨V,hV,l,r,b,hl,hb,hb'⟩ := Position.immersed_lift D.j (𝟙 _) U.ι
    (D.A.analytic _ (D.inside _ hx)) (Eventually.of_forall fun z => ⟨_,(Category.comp_id _).symm⟩)
    y hy
  rw [Category.comp_id] at hl
  refine ⟨fun z => b z ≫ r,hb.comp r,?_,?_⟩
  · filter_upwards [D.coord_analytic.continuousAt.eventually hb'] with z hz
    change (b (D.coord z) ≫ r) ≫ U.ι = D.A.point (D.coord z) ≫ D.j
    rw [Category.assoc,← hl,← Category.assoc,hz]
  intro h₀
  have ht := D.A.analytic _ (D.inside _ hx)
  have H (v : Model 1) : Jet.point ht v ≫ D.j = Jet.point (hb.comp r) v ≫ U.ι := by
    rw [← Jet.point_comp hb ht l hb' v,Category.assoc,hl,← Category.assoc]
    exact congrArg (· ≫ U.ι) (Jet.point_comp hb (hb.comp r) r
      (Eventually.of_forall fun _ => rfl) v)
  have hu : Jet.point ht (fun _ => 1) = Jet.point ht 0 := by
    apply (cancel_mono D.j).mp
    rw [H,H,h₀]
  have hq := Jet.zero_direction ht (fun _ => 1) D.A.projection id
    ((D.A.isOpen.eventually_mem (D.inside _ hx)).mono fun z hz => D.A.section_eq _ hz)
    differentiableAt_id (by rw [hu,Jet.point_zero,Category.assoc,D.A.section_eq _ (D.inside _ hx)]
                            rfl)
  rw [fderiv_id] at hq
  exact one_ne_zero (congrFun hq 0 : (1 : ℂ) = 0)

theorem read_tangent [IsAffine U] (hx : x ∈ closedBall (0 : ℂ) D.r)
    (h : ⊤ ≤ D.point x ⁻¹ᵁ U) :
    ∃ s : Γ(X, U), deriv (D.readOn s) x ≠ 0 := by
  obtain ⟨b,a,hb,hn⟩ := D.lift_tangent hx h
  by_contra! hh
  apply hn
  apply Jet.read_injective
  apply RingHom.ext
  intro s
  rw [Jet.point_value,Jet.point_value,map_zero]
  let f := fun z => complexPointEval (b z) s
  have he : D.readOn (U.topIso.hom s) =ᶠ[𝓝 x] f ∘ D.coord := by
    filter_upwards [hb,D.on_open hx h] with z hz hm
    rw [D.readOn_eq _ hm,actualMarkedOpenEvaluation_factorization _ _ _ _ hz]
    change complexPointEval (b (D.coord z)) (U.topIso.inv (U.topIso.hom s)) = _
    exact congrArg (complexPointEval (b (D.coord z)))
      (ConcreteCategory.congr_hom U.topIso.hom_inv_id s)
  have hg : HasDerivAt D.coord (fun _ => 1) x := by
    rw [hasDerivAt_pi]
    exact fun _ => (hasDerivAt_id' x).const_add D.c
  have hf : AnalyticAt ℂ f (D.coord x) := a.self_of_nhds s
  have hk := (hf.differentiableAt.hasFDerivAt.comp_hasDerivAt x hg).deriv
  rw [← he.deriv_eq,hh] at hk
  exact congrArg (fun t => (complexPointEval (b (D.coord x)) s,t)) hk.symm

end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
