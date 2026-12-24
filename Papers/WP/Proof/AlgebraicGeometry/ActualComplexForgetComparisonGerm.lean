import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTransport

/-! Projecting an analytic comparison germ selects an actual comparison on the target atlas. -/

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

namespace Projection

variable {P : Pieces Y d} {Q : Pieces Z e} {H : DropSystem g n}
    (F : Projection H Q P) {S : Q.Pairs} (R : P.Pairs)

variable (a : Arrow S) (x : Model e)

abbrev pair := R (F.onIndex a.i) (F.onIndex a.j)

structure ComparisonGerm where
  route : F.Transport a x
  v : route.T ⟶ (F.pair R a).W
  factors : route.chart.span.Factors (F.pair R a).span v
  source : F.onChart a.i x ∈ (P (F.onIndex a.i)).coordinates.domain
  target : F.onChart a.j (a.branch.change x) ∈ (P (F.onIndex a.j)).coordinates.domain
  left : (route.path x ≫ v) ≫ (F.pair R a).span.left =
    (P (F.onIndex a.i)).coordinates.point (F.onChart a.i x)
  right : (route.path x ≫ v) ≫ (F.pair R a).span.right =
    (P (F.onIndex a.j)).coordinates.point (F.onChart a.j (a.branch.change x))

theorem exists_germ (hx : x ∈ (diagram S).overlap a) :
    Nonempty (F.ComparisonGerm R a x) := by
  obtain ⟨T⟩ := F.transport a hx
  obtain ⟨v,hv,_⟩ := (F.pair R a).universal T.chart.span
  obtain ⟨hl,hr⟩ := (F.project_point R a hx T hv).self_of_nhds
  exact ⟨⟨T, v, hv, F.mapsChart a.i (a.branch.source hx),
    F.mapsChart a.j (a.branch.target (a.branch.change.map_source hx)),hl,hr⟩⟩

namespace ComparisonGerm

variable {F R a x} (G : F.ComparisonGerm R a x)

def arrow : Arrow R :=
  ⟨F.onIndex a.i,F.onIndex a.j, F.onChart a.i x,F.onChart a.j (a.branch.change x),
    G.route.path x ≫ G.v,G.source,G.target,G.left,G.right⟩

set_option maxHeartbeats 1400000 in
-- Étale uniqueness compares the actual branch with the path on the common curve.
theorem commutes (hx : x ∈ (diagram S).overlap a) :
    ∀ᶠ z in 𝓝 x, F.onChart a.i z ∈ (diagram R).overlap G.arrow ∧
      G.arrow.branch.point (F.onChart a.i z) = G.route.path z ≫ G.v ∧
      G.arrow.branch.change (F.onChart a.i z) = F.onChart a.j (a.branch.change z) := by
  let _ := (F.pair R a).affine
  let _ := (F.pair R a).left
  let f := F.onChart a.i
  let b := G.arrow
  have hm : f x ∈ b.branch.change.source := b.branch.center
  have hf : AnalyticAt ℂ f x := F.analytic _ x (a.branch.source hx)
  have hu := hf.continuousAt.eventually (b.branch.change.open_source.eventually_mem hm)
  have hv := F.project_point R a hx G.route G.factors
  have he : ∀ᶠ z in 𝓝 x, b.branch.point (f z) = G.route.path z ≫ G.v := by
    apply unique_germ (F.pair R a).span.left
      (precompose (b.branch.regular _ hm) hf) (G.route.regular.comp G.v)
    · exact b.branch.at_center
    filter_upwards [hu,hv] with z hz hz'
    exact (b.branch.left _ hz).trans hz'.1.symm
  filter_upwards [hu,he,hv,a.branch.change.open_source.eventually_mem hx] with z hz hz' hv' hw
  refine ⟨hz,hz', (P (F.onIndex a.j)).coordinates.injOn
    (b.branch.target (b.branch.change.map_source hz))
    (F.mapsChart a.j (a.branch.target (a.branch.change.map_source hw))) ?_⟩
  exact (b.branch.right _ hz).symm.trans ((congrArg (· ≫ (F.pair R a).span.right) hz').trans hv'.2)

end ComparisonGerm

end Projection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
