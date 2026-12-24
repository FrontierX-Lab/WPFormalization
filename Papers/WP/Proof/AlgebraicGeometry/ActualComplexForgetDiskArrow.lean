import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFibreSystem

/-! A single atlas comparison arrow realizes a one-variable analytic overlap germ. -/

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

theorem realizes_branch {x : Model d} {K : Set (Model d)} (hx : x ∈ (P i).coordinates.domain)
    (hK : K ⊆ (P j).coordinates.domain) (a : Pieces.Fibre R i j x K) :
    ∃ u : Arrow R, u.i = i ∧ u.j = j ∧ x ∈ u.branch.change.source ∧
      u.branch.change =ᶠ[𝓝 x] (Pieces.germ hx hK a).arrow := by
  let _ := (R i j).affine
  let _ := (P i).affine
  let _ := (R i j).left
  let u : Arrow R := ⟨i,j,x,a.val.1,a.val.2,hx,hK a.property.1,
    a.property.2.1,a.property.2.2⟩
  let G := Pieces.germ hx hK a
  let B := u.branch
  have hm : x ∈ B.change.source := B.center
  have he := B.change.open_source.eventually_mem hm
  have hp : ∀ᶠ z in 𝓝 x, B.point z = G.point z := by
    apply unique_germ (R i j).span.left (B.regular x hm) G.lift.analytic
    · exact B.at_center.trans G.lift.at_center.symm
    filter_upwards [he,G.lift.projects] with z hz hz'
    exact (B.left z hz).trans hz'.symm
  refine ⟨u,rfl,rfl,hm,?_⟩
  filter_upwards [hp,he,G.side] with z hz hz' h
  apply (P j).coordinates.injOn (B.target (B.change.map_source hz')) h.2.1
  exact (B.right _ hz').symm.trans ((congrArg (· ≫ (R i j).span.right) hz).trans h.2.2)

theorem arrow_germ {f g : ℂ → Model d} {x : ℂ}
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
  obtain ⟨a,ha⟩ := frequently_exists.mp ((hb.filter_mono nhdsWithin_le_nhds).frequently :
    ∃ᶠ t in 𝓝[≠] x, ∃ a : Pieces.Fibre R i j (f x) K,
      (Pieces.germ hi hK a).arrow (f t) = g t)
  have h₁ : (Pieces.germ hi hK a).arrow ∘ f =ᶠ[𝓝 x] g :=
    (((Pieces.germ hi hK a).analytic.comp hf).frequently_eq_iff_eventually_eq hg).mp ha
  obtain ⟨u,hu,hv,hw,he⟩ := realizes_branch R hi hK a
  exact ⟨u,hu,hv,hw,(he.comp_tendsto hf.continuousAt.tendsto).trans h₁⟩


end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
