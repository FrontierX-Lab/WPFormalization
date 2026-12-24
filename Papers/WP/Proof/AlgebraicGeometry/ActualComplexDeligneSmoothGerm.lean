import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneCanonicalComparison

/-! Choose a high affine chart inside the smooth locus before lifting all symbol equations. -/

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

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

open Deligne.Split.Vanishing ArbitraryLogarithmic
local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {j : Index Y} {x : Model d}
    (S : System F (P.curve j x)) (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)
    {B : Type} [CommRing B] (p : pt B ⟶ (P.family j).base)
    (s : Model d → Point (pt B))
    (hs : ∀ᶠ y in 𝓝 x, s y ≫ p = (P j).coordinates.point y)
    (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
    [Smooth (P.curve j x).prestable.projection]

open Deligne Deligne.Symbol Moving
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "C₀" => Pieces.curve P j x

include hx in
theorem high_smooth_base (hr : 2 < 2 * g + n) :
    ∃ (B : Type) (_ : CommRing B) (p : pt B ⟶ (P.family j).base) (_ : IsOpenImmersion p)
      (z : Point (pt B)), z ≫ p = (P j).coordinates.point x ∧
      Smooth (cartesianStableFamily base p).prestable.projection ∧
      Nonempty (High (cartesianStableFamily base p)) := by
  obtain ⟨B,hB,p,hp,s,hp',_,hs⟩ := smooth_affine_base hx
  obtain ⟨T,hT,q,hq,z,hz,⟨b⟩⟩ :=
    high_chart (cartesianStableFamily base p) (p ≫ (P.family j).ground) hr (s x)
  let i := (cartesianStableFamilyComposition p q).app base
  refine ⟨T,hT,q ≫ p,inferInstance,z,?_,?_,⟨⟨_,_,_,b.five.move i,b.six.move i,b.eight.move i⟩⟩⟩
  · rw [← Category.assoc,hz]
    exact hs.self_of_nhds
  let a := (Tail.stage base p q (q ≫ p) rfl).inv
  rw [← a.hom_over]
  change Smooth (a.iso.hom ≫ pullback.snd (cartesianStableFamily base p).prestable.projection q)
  infer_instance

include hx in
theorem smooth_germ (b₀ : TripleFrame base) (hr : 2 < 2 * g + n) :
    ∃ (B : Type) (_ : CommRing B) (M : Symbol.Germ B b₀ (P j).coordinates x),
      Smooth (cartesianStableFamily base M.p).prestable.projection := by
  let _ := (P j).affine
  obtain ⟨R,hR,p,hp,z,hz,hs,⟨b⟩⟩ := high_smooth_base hx hr
  obtain ⟨a,ha⟩ := affine_lift p ((P j).coordinates.analytic _ hx) hz
  have he : a x ≫ p ≫ (P.family j).ground = 𝟙 _ := by
    rw [← Category.assoc,ha.at_center,hz]
    exact (P j).coordinates.ground_eq hx
  obtain ⟨L⟩ := seed p b₀ b (a x) hr (P.family j).ground he
  exact ⟨R,hR,⟨p,hp,b,a,ha.projects,ha.analytic,L⟩,hs⟩

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
