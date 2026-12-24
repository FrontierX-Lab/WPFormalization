import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPatchPair

/-! A single injective neighborhood for the full closed patch. -/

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

variable (D : Patch F C)

def traceSet := D.a '' closedBall (0 : ℂ) D.disk.r

theorem trace_compact : IsCompact D.traceSet :=
  (isCompact_closedBall _ _).image D.smooth.continuous

theorem trace_inj : Set.InjOn D.pair D.traceSet := by
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
  rw [D.pair_at hs,D.pair_at ht] at h
  exact congrArg D.a (congrArg Prod.snd h)

variable (he : e = d + 1) (hY : chartAtlas Y) (hZ : chartAtlas Z)
  [Smooth C.prestable.projection]

include he hY hZ

theorem pair_inverse {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) D.disk.r) :
    ∃ p : OpenPartialHomeomorph (Model e) (Model d × ℂ),
      ⇑p = D.pair ∧ D.a z ∈ p.source ∧ AnalyticAt ℂ p.symm (D.pair (D.a z)) := by
  have hs : Smooth (P.curve (F.onIndex D.i) (F.onChart D.i (D.a z))).prestable.projection := by
    rw [D.projects z hz,← D.u.hom_over]
    infer_instance
  have hv := D.vertical_vector hz
  exact Transverse.pair_inverse he (F.analytic _ _ (D.lands z)) (D.read z hz)
    (F.rank_smooth hr hY hZ _ (D.lands z) hs) _ hv.1 (by rw [hv.2]; exact one_ne_zero)

theorem tube :
    ∃ U, IsOpen U ∧ D.traceSet ⊆ U ∧ Set.InjOn D.pair U := by
  apply D.trace_inj.exists_isOpen_superset D.trace_compact
  · rintro _ ⟨z,hz,rfl⟩
    exact (D.pair_analytic hz).continuousAt
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨p,hp,hu,_⟩ := D.pair_inverse he hY hZ hz
  exact ⟨p.source,p.open_source.mem_nhds hu,hp ▸ p.injOn⟩
end Patch

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
