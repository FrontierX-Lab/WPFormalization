import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickWeight
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickAvoid

/-! The hyperbolic cotangent norm is bounded below even at the boundary of the stable atlas. -/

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

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g (n + 1)} {Z : κ → Family g (n + 1)}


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


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections


open StableReal.Joint StableReal.Joint.Surface
open WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.AlgebraicGeometry.CurveGenus
open Deligne.Retained Deligne.Retained.Valuation

variable [∀ a, SmoothOfRelativeDimension d (Y a).ground]
    {hr : 2 < 2 * g + n} (U : UniformizesCurves hr)

local notation "ε" => actualMarkedOpenEvaluation

include hx in
theorem uniform_disk :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ y in 𝓝 x, ∀ (_ : Smooth (P.curve j y).prestable.projection),
      b ≤ cotangentWeight hr U (F := P.curve j y)
        (fibreFrame ((coords).point y) ((P j).frames 0)) := by
  let _ := (P j).affine
  obtain ⟨M,hM,u,hu,a,t,ha,h⟩ := coordinates hx 0
  have hq : ∀ᶠ q in 𝓝 (x, (0 : ℂ)),
      ∀ i : Fin n, a q ≫ u ≠ (coords).point q.1 ≫ (mark) i.succ := by
    apply eventually_all.mpr
    intro i
    let _ : IsClosedImmersion ((mark) i.succ) :=
      stableMarked_section_isClosedImmersion (base) _
    have he : Disjoint (Set.range (a (x, 0) ≫ u)) (Set.range ((mark) i.succ)) := by
      rw [ha.self_of_nhds]
      apply Disjoint.mono_left _ ((base).prestable.disjoint (Fin.succ_ne_zero i).symm)
      rintro _ ⟨t,rfl⟩
      exact ⟨(coords).point x t,rfl⟩
    exact (avoids h.self_of_nhds.1 u ((mark) i.succ) he).mono fun q hq => hq _
  obtain ⟨W,v,hv⟩ := centered_test ((mark) 0) (pr) ((base).prestable.section_eq 0) u t
  have hc : ⊤ ≤ (coords).point x ⁻¹ᵁ ((mark) 0) ⁻¹ᵁ W := by
    have h' := (hv (a (x, 0)) (a (x, 0)) (by
      rw [ha.self_of_nhds,Category.assoc,← Category.assoc ((mark) 0),
        (base).prestable.section_eq,Category.id_comp])).choose
    rw [ha.self_of_nhds] at h'
    exact h'
  obtain ⟨K,hK,hb⟩ := neighborhood ((coords).analytic _ hx) hc
    (coefficient (base) ((P j).frames 0) v)
  have hd := h.and hq
  rw [nhds_prod_eq] at hd
  obtain ⟨b,hb',r,hr',hd⟩ := eventually_prod_nhds_iff.mp hd
  refine ⟨r ^ 2 / (16 * K), by positivity, ?_⟩
  filter_upwards [ha,hb,hb',(coords).isOpen.eventually_mem hx] with y hy hy' hm h₀ hsm
  obtain ⟨hp,hp'⟩ := hy'
  let p := (coords).point y
  let _ : IsClosedImmersion p := isClosedImmersion_of_comp_eq_id (P.family j).ground p
    ((coords).ground_eq h₀)
  let _ : Smooth (cartesianStableFamily (base) p).prestable.projection := hsm
  have hl := disk_weight (base) ((P j).frames 0) v p U u (a := fun z => a (y,z)) hp hr' hy
    (by
      intro z hz
      have h' := hd hm hz
      have hh : AnalyticPoints (fun z => a (y,z)) z := by
        have hf : AnalyticAt ℂ (fun z : ℂ => (y,z)) z := analyticAt_const.prod analyticAt_id
        filter_upwards [hf.continuousAt.eventually h'.1.1] with t ht r
        exact (ht r).comp (analyticAt_const.prod analyticAt_id)
      have he : (a (y,z) ≫ u) ≫ pr = (coords).point y := (Category.assoc _ _ _).trans h'.1.2.1
      obtain ⟨hw,hw'⟩ := hv (a (y,z)) (a (y,0)) (by rw [← Category.assoc,he,hy])
      refine ⟨hh,he,h'.2,hw,hw'.trans ?_⟩
      rw [h'.1.2.2,add_sub_cancel_right])
  rw [div_le_iff₀ (by positivity),mul_comm _ (16 * K)]
  exact hl.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp' (by norm_num)) (cotangentWeight_pos hr U _).le)

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
