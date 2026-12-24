import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchLocalIso

/-! Local analytic charts for the moving point at every parameter on the closed disk. -/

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

namespace Patch

variable {j : Index Y} {x : Model d} (D : Patch F (P.curve j x))
    (R : P.Pairs) (hx : x ∈ (P j).coordinates.domain)


variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth (P.curve j x).prestable.projection]


include R hx he hY hZ

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]

local notation "H₀" => familyPoint D R hx he hY hZ

theorem neighborhood {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (u : U ⟶ (P.family j).family.prestable.curve)
      (_ : IsOpenImmersion u)
      (A : LocalChart (u ≫ (P.family j).family.prestable.projection ≫ (P.family j).ground) (d + 1))
      (p : OpenPartialHomeomorph (Model d × ℂ) (Model (d + 1))),
      (x, z) ∈ p.source ∧ AnalyticAt ℂ p (x,z) ∧ AnalyticAt ℂ p.symm (p (x,z)) ∧
        ∀ᶠ t in 𝓝 (x,z), p t ∈ A.domain ∧ A.point (p t) ≫ u = (H₀) t := by
  obtain ⟨U,hU,u,hu,A,w,hw,hv⟩ := total_chart hx ((H₀) (x,z))
    (D.family_base R hx he hY hZ hz).self_of_nhds
  obtain ⟨f,hf,_,hg⟩ := D.read_family R hx he hY hZ u A hz hw hv.symm
  obtain ⟨p,hp,h₀,hi⟩ := D.invertible R hx he hY hZ u A hf hg hz
  subst f
  exact ⟨_,hU,u,hu,A,p,h₀,hf,hi,hg⟩

theorem locally_injective {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∃ V ∈ 𝓝 (x,z), Set.InjOn (H₀) V := by
  obtain ⟨U,_,u,hu,A,p,hp,_,_,hg⟩ := D.neighborhood R hx he hY hZ hz
  refine ⟨_,inter_mem (p.open_source.mem_nhds hp) hg,?_⟩
  rintro a ⟨ha,ha',ha''⟩ b ⟨hb,hb',hb''⟩ h
  exact p.injOn ha hb (A.injOn ha' hb' ((cancel_mono u).mp (ha''.trans (h.trans hb''.symm))))
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
