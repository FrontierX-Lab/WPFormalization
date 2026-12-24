import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeDefined

/-! Changing local source frames cancels from the holomorphic target-to-target transitions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas

open StableReal ComplexEtale

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)


namespace Frame

variable {i j : Idx} {x y : Model d} (A B : Frame i x) (C : Frame j y)
    (f : (P).curve i x ⟶ (P).curve j y)

theorem identity_comp :
    Chart.gl A.center C.center (A.point C f) =
      Chart.gl A.center B.center (A.point B (𝟙 _)) * Chart.gl B.center C.center (B.point C f) := by
  rw [Chart.gl_pair _ _ _ _ _ (A.compatible B C (𝟙 _) f)]
  apply congrArg (Chart.gl _ _)
  exact ((A.point_comp B C (𝟙 _) f).trans (congrArg (A.point C) (Category.id_comp f))).symm

end Frame

namespace FramedCover

variable {U : FramedCover} {i : Idx} {z y : (P i).coordinates.domain}
  (h : U.Regular i z y) (a b : U.Sheets i y)

namespace Defined

variable {t : Model d} (u : U.Defined i z t) (v : U.Defined i y t)

theorem factor
    (hc : (U.chart i z (h.embedding a)).point t = (U.chart i y a).point t)
    (hp : U.position i z (h.embedding a) t = U.position i y a t) :
    (U.arrow i z (h.embedding a)).gauge.frame t =
      Chart.gl u.fromFrame.center v.fromFrame.center (u.fromFrame.point v.fromFrame (𝟙 _)) *
        (U.arrow i y a).gauge.frame t := by
  obtain ⟨f,hf⟩ := v.exists_map a
  let G := U.destination i y a
  have hw : ((P).comparisonOfIso u.inside (v.right a).1 f).Factors
      (R₀ i G).span ((U.chart i z (h.embedding a)).point t) := by
    rw [hc]
    exact hf
  let H : Frame G (U.position i y a t) :=
    ⟨(v.right a).1,(U.window a.1).x,(U.window a.1).param (U.position i y a t),v.lands a⟩
  have hu : (U.arrow i z (h.embedding a)).branch t = u.fromFrame.point H f :=
    u.frame_value (h.embedding a) f (v.right a).1 hw hp (v.lands a)
  have hv : (U.arrow i y a).branch t = v.fromFrame.point H f :=
    v.frame_value a f (v.right a).1 hf rfl (v.lands a)
  refine (congrArg (Chart.gl u.fromFrame.center H.center) hu).trans ?_
  exact (u.fromFrame.identity_comp v.fromFrame H f).trans
    (congrArg (_ * ·) (congrArg (Chart.gl v.fromFrame.center H.center) hv.symm))

end Defined

namespace Regular

theorem step_germ (hu : ∀ᶠ t in 𝓝 y.val, U.Defined i z t)
    (hs : ∀ᶠ t in 𝓝 y.val, (U.step i z (h.embedding a) (h.embedding b)).gauge.frame t =
      ((U.arrow i z (h.embedding a)).gauge.frame t)⁻¹ *
        (U.arrow i z (h.embedding b)).gauge.frame t) :
    (U.step i y a b).gauge.frame =ᶠ[𝓝 y.val]
      (U.step i z (h.embedding a) (h.embedding b)).gauge.frame := by
  filter_upwards [hu,U.defined_near i y,hs,U.step_frame i y a b,h.comparison_germ a,
    h.comparison_germ b,h.position_germ a,h.position_germ b]
      with t u v h₁ h₂ ha hb ha' hb'
  rw [h₁,h₂,Defined.factor h a u v ha ha',Defined.factor h b u v hb hb',
    mul_inv_rev,mul_assoc,inv_mul_cancel_left]

end Regular

theorem nearby (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain) :
    ∀ᶠ y in 𝓝 z, ∃ e : U.Sheets i y ↪ U.Sheets i z,
      (∀ a, U.weight i y a =ᶠ[𝓝 y.val] U.weight i z (e a)) ∧
      (∀ b, b ∉ Set.range e → U.weight i z b =ᶠ[𝓝 y.val] fun _ => 0) ∧
      (∀ a b, (U.step i y a b).gauge.frame =ᶠ[𝓝 y.val] (U.step i z (e a) (e b)).gauge.frame) := by
  let _ := U.sheetsFintype i z
  have ht := continuous_subtype_val.continuousAt (x := z)
  have hs := eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_eventually_nhds.mpr (U.step_frame i z a b)
  filter_upwards [U.regular_near i z,
    ht.eventually (eventually_eventually_nhds.mpr (U.defined_near i z)),ht.eventually hs]
    with y h hu hh
  exact ⟨h.embedding,h.weight_germ,h.missing_weight,fun a b =>
    h.step_germ a b hu (hh (h.embedding a) (h.embedding b))⟩

end FramedCover
end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas
