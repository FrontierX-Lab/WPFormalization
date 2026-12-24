import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFiniteAnalytic

/-! Finite holomorphic comparisons on a ball in the moving total space. -/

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

variable {P : Pieces Y d} (R : P.Pairs) {i j : Index Y}

theorem arrow_germ_total {A : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {f g : A → Model d} {x : A}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) (hi : f x ∈ (P i).coordinates.domain)
    (hj : g x ∈ (P j).coordinates.domain)
    (h : ∀ᶠ z in 𝓝 x, Nonempty (P.curve i (f z) ⟶ P.curve j (g z))) :
    ∃ a : Arrow R, a.i = i ∧ a.j = j ∧ f x ∈ a.branch.change.source ∧
      a.branch.change ∘ f =ᶠ[𝓝 x] g := by
  obtain ⟨K,hc,h₀,hK⟩ := exists_compact_subset (P j).coordinates.isOpen hj
  have hm : ∀ᶠ z in 𝓝 (g x), z ∈ K := mem_interior_iff_mem_nhds.mp h₀
  have hb : ∀ᶠ t in 𝓝 x, ∃ a : Pieces.Fibre R i j (f x) K,
      (Pieces.germ hi hK a).arrow (f t) = g t := by
    filter_upwards [h,hf.continuousAt.eventually ((P i).coordinates.isOpen.eventually_mem hi),
      hg.continuousAt.eventually hm,hf.continuousAt.eventually (branches_cover R hi hc hK)]
      with t ht ht' ht'' ht'''
    obtain ⟨w,hw,_⟩ := realizes_iso R ht' (hK ht'') ht.some
    obtain ⟨a,ha⟩ := ht''' (g t,w) ⟨ht'',hw.1,hw.2.1⟩
    exact ⟨a,(congrArg Prod.fst ha).symm⟩
  let _ := fibre_finite R hi hc hK
  obtain ⟨a,h₁⟩ := finite_analytic
    (f := fun a : Pieces.Fibre R i j (f x) K => (Pieces.germ hi hK a).arrow ∘ f)
    (fun a => (Pieces.germ hi hK a).analytic.comp hf) hg hb
  obtain ⟨u,hu,hv,hw,he⟩ := realizes_branch R hi hK a
  exact ⟨u,hu,hv,hw,(he.comp_tendsto hf.continuousAt.tendsto).trans h₁⟩


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
