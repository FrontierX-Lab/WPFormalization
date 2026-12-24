import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDiskEmbedded

/-! Detect the derivative from agreement on the original closed disk, including its boundary. -/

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
theorem embedded_derivative (hx : x ∈ closedBall (0 : ℂ) D.r) (hw : w ∈ A.domain)
    (he : D.point x ≫ i = A.point w ≫ u)
    {g : ℂ → Model d} (hg : DifferentiableAt ℂ g x)
    (ha : ∀ᶠ y in 𝓝 x, y ∈ closedBall (0 : ℂ) D.r →
      g y ∈ A.domain ∧ A.point (g y) ≫ u = D.point y ≫ i) : deriv g x ≠ 0 := by
  obtain ⟨f,hf,_,hn,ht⟩ := D.embedded i h u A hx hw he
  have hv : HasDerivAt D.coord (fun _ => 1) x := by
    rw [hasDerivAt_pi]
    exact fun _ => (hasDerivAt_id' x).const_add D.c
  have heq : g =ᶠ[𝓝[closedBall (0 : ℂ) D.r] x] f ∘ D.coord := by
    filter_upwards [ha.filter_mono nhdsWithin_le_nhds,
      (hv.continuousAt.eventually ht).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with y hy ht' h'
    apply A.injOn (hy h').1 ht'.1
    apply (cancel_mono u).mp
    rw [(hy h').2,ht'.2]
    exact Category.assoc _ _ _
  have hi : (interior (closedBall (0 : ℂ) D.r)).Nonempty :=
    ⟨0,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ D.pos)⟩
  have hu : UniqueDiffWithinAt ℂ (closedBall (0 : ℂ) D.r) x :=
    (uniqueDiffOn_convex (convex_closedBall _ _) hi _ hx).mono_field
  have hd := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt x hv
  rw [hu.eq_deriv _ hg.hasDerivAt.hasDerivWithinAt
    (hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq hx)]
  exact hn
end Disk

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
