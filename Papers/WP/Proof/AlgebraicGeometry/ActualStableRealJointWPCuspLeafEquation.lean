import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCuspLeafLap
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafLiouville

/-! Read the vertical Liouville equation as a scalar equation on each centered disk. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Filter Metric Set InnerProductSpace Laplacian
open scoped ContDiff Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale.Pieces.Moving ComplexEtale.Pieces.Moving.FibreIntegral
namespace Physical.Liouville
namespace Puncture

open ComplexEtale Boundary
variable {d : ℕ} {u : Model d × ℂ → ℝ} {p : Model d × ℂ}
local notation "Z" => (ver (Model d) 1, ver (Model d) Complex.I)

theorem leaf_equation (hu : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ u q)
    (h : Equation Z (asComplex u) p) : leafLap u p = 4 * Real.exp (u p) := by
  obtain ⟨f, hf, he⟩ := extend_germ hu
  have hh : asComplex f =ᶠ[𝓝 p] asComplex u := he.fun_comp Complex.ofReal
  have hq : Equation Z (asComplex f) p :=
    ⟨Eventually.of_forall fun _ => asComplex_smooth hf.contDiffAt,
      Eventually.of_forall fun _ => Complex.conj_ofReal _,
      (mixed_germ hh _ _).trans (h.2.2.trans (hh.symm.fun_comp Complex.exp))⟩
  have ht : Tendsto (fun z : ℂ => (p.1, z)) (𝓝 p.2) (𝓝 p) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he' : (fun z => f (p.1, z)) =ᶠ[𝓝 p.2] (fun z => u (p.1, z)) := ht.eventually he
  have ha : leafLap f p = leafLap u p := (laplacian_congr_nhds he').self_of_nhds
  rw [← ha, ← he.self_of_nhds, leaf_formula (Eventually.of_forall fun _ => hf.contDiffAt)]
  exact laplace_eq hf hq

theorem slice_complete {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E × ℂ → ℝ} {b : E} {r : ℝ} (hc : CompleteCusp (fun z => v (b, z)) 0)
    (h : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 →
      ContDiffAt ℝ ∞ v (b, z) ∧ leafLap v (b, z) = 4 * Real.exp (v (b, z))) :
    CompleteDisk r (fun z => v (b, z)) := by
  refine ⟨hc, fun z hz hn => ?_⟩
  obtain ⟨hu, he⟩ := h z hz hn
  have ht : ContDiffAt ℝ ∞ (fun w : ℂ => (b, w)) z := contDiffAt_const.prodMk contDiffAt_id
  exact ⟨hu.comp z ht, he⟩

theorem finished_disk {y : Model d} {r : ℝ}
    (hc : CompleteCusp (fun z => u (y, z)) 0)
    (h : ∀ z ∈ closedBall (0 : ℂ) r, z ≠ 0 →
      (∀ᶠ q in 𝓝 (y, z), ContDiffAt ℝ ∞ u q) ∧ Equation Z (asComplex u) (y, z)) :
    CompleteDisk r (fun z => u (y, z)) := by
  apply slice_complete (v := u) (b := y) hc
  intro z hz hn
  obtain ⟨hu, he⟩ := h z hz hn
  exact ⟨hu.self_of_nhds, leaf_equation hu he⟩

end Puncture
end Physical.Liouville
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
