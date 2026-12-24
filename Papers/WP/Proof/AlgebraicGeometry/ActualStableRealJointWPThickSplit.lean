import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafSection
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickUniform
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCollarSchwarz

/-! A marked section gives a product chart whose vertical coordinate is algebraic. -/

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

open Tail SepTree.Cutting Metric

variable {P : Pieces Y d} {j : Index Y} {x : Model d}
    (hx : x ∈ (P j).coordinates.domain)

namespace MarkDisk

local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "coords" => FramedChart.coordinates (P j)
local notation "base" => StableMarkedFamilyOver.family (P.family j)


theorem split {f : Model (d + 1) → Model d} {s : Model d → Model (d + 1)}
    (hf : AnalyticAt ℂ f (s x)) (hs : AnalyticAt ℂ s x) (he : f ∘ s =ᶠ[𝓝 x] id) :
    ∃ (l : Fin (d + 1)) (a : Model d × ℂ → Model (d + 1)),
      (∀ᶠ y in 𝓝 x, a (y, 0) = s y) ∧
      ∀ᶠ q in 𝓝 (x, (0 : ℂ)), AnalyticAt ℂ a q ∧ f (a q) = q.1 ∧
        a q l = q.2 + s q.1 l := by
  let L := fderiv ℂ f (s x)
  have hr : Function.Surjective L := by
    have h := hf.differentiableAt.hasFDerivAt.comp x hs.differentiableAt.hasFDerivAt
    have h' := h.fderiv.symm.trans (he.fderiv_eq.trans (fderiv_id (𝕜 := ℂ)))
    exact fun v => ⟨_, DFunLike.congr_fun h' v⟩
  have hk : L.toLinearMap.ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [Model])
  obtain ⟨v,hv,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
  let r : Model (d + 1) →L[ℂ] ℂ := ContinuousLinearMap.proj l
  have hv' : fderiv ℂ r (s x) v ≠ 0 := by rw [r.fderiv]; exact hl
  obtain ⟨p,hp,hm,ha⟩ := Transverse.pair_inverse rfl hf (r.analyticAt _) hr v hv hv'
  let u := fun q : Model d × ℂ => (q.1, q.2 + r (s q.1))
  have hu : AnalyticAt ℂ u (x, (0 : ℂ)) :=
    analyticAt_fst.prod (analyticAt_snd.add ((r.analyticAt _).comp (hs.comp analyticAt_fst)))
  have hc : u (x, 0) = p (s x) := by
    rw [hp]
    exact Prod.ext (show x = f (s x) from he.self_of_nhds.symm) (zero_add _)
  rw [← show p (s x) = _ from congrFun hp (s x),← hc] at ha
  refine ⟨l, p.symm ∘ u, ?_, ?_⟩
  · filter_upwards [hs.continuousAt.eventually (p.open_source.eventually_mem hm),he]
      with y hy he'
    have h : u (y, 0) = p (s y) := by
      rw [hp]
      exact Prod.ext (show y = f (s y) from he'.symm) (zero_add _)
    exact (congrArg p.symm h).trans (p.left_inv hy)
  have ht : u (x, 0) ∈ p.target := hc.symm ▸ p.map_source hm
  filter_upwards [(ha.comp hu).eventually_analyticAt,
    hu.continuousAt.eventually (p.open_target.eventually_mem ht)] with q hq h
  have h' := p.right_inv h
  rw [hp] at h'
  exact ⟨hq,congrArg Prod.fst h',congrArg Prod.snd h'⟩

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
