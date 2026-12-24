import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilySlice
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSeparatedPair

/-! Limits of coincident points in different charts on the same slice. -/

noncomputable section
set_option autoImplicit false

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

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

namespace FamilySlice

variable {y : Model d} (D E : FamilySlice P j y)

theorem affine_limit {I : Type} {l : Filter I} {a : I → ℂ} {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) D.radius) (ha : Tendsto a l (𝓝 z)) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (u : U ⟶ X) (b : I → Point U) (v : Point U),
      PointLimit b l v ∧ v ≫ u = D.point z ∧ ∀ᶠ i in l, b i ≫ u = D.point (a i) := by
  obtain ⟨_,_,U,hU,u,hu,A,p,_,hp,_,hg⟩ := D.germ z hz
  have ht : Tendsto (fun i => (y, a i)) l (𝓝 (y, z)) := tendsto_const_nhds.prodMk_nhds ha
  refine ⟨U,hU,u,fun i => A.point (p (y, a i)),_,?_,hg.self_of_nhds.2,
    (ht.eventually hg).mono fun _ h => h.2⟩
  intro r
  exact ((A.analytic _ hg.self_of_nhds.1).self_of_nhds r).continuousAt.tendsto.comp
    (hp.continuousAt.tendsto.comp ht)

theorem same_limit {I : Type} {l : Ultrafilter I} {a b : I → ℂ} {z t : ℂ}
    (hz : z ∈ ball (0 : ℂ) D.radius) (ht : t ∈ ball (0 : ℂ) E.radius)
    (ha : Tendsto a l (𝓝 z)) (hb : Tendsto b l (𝓝 t))
    (he : ∀ᶠ i in (l : Filter I), D.point (a i) = E.point (b i)) :
    D.point z = E.point t := by
  let _ := (P.family j).family.prestable.proper
  obtain ⟨U,hU,u,c,v,hc,hv,hv'⟩ := D.affine_limit hz ha
  obtain ⟨V,hV,r,d,w,hd,hw,hw'⟩ := E.affine_limit ht hb
  rw [← hv,← hw]
  apply separated_pair_limit (pr) u r hc hd
  filter_upwards [he,hv',hw'] with i hi h₁ h₂
  rw [h₁,h₂,hi]

end FamilySlice

end System
end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
