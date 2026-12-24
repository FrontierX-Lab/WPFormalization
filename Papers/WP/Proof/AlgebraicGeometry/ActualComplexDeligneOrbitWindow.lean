import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFixedTransfer

/-! An open chart neighbourhood projects onto an orbit neighbourhood. -/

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

open SmoothingDensity

namespace Projection

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)
local notation "o" => IsLocalRing.closedPoint ℂ
local notation "p₀" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family (F.onIndex i))))

open Fibre

open Pieces.Moving.FibreIntegral.Relative LogCorrection

variable (R : P.Pairs) {S : Q.Pairs}
    {j : Index Z} {x y : Model e}

theorem orbit_window (S : Q.Pairs) (hx : x ∈ (Q i).coordinates.domain)
    {U : Set (Model e)} (hu : U ∈ 𝓝 x) :
    ∀ᶠ v in 𝓝 (Q.orbit ⟨i,x,hx⟩), ∃ w ∈ U, ∃ hw : w ∈ (Q i).coordinates.domain,
      Q.orbit ⟨i,w,hw⟩ = v := by
  obtain ⟨u,h,hs,he⟩ := cutoff_at Q i x
    (inter_mem hu ((Q i).coordinates.isOpen.mem_nhds hx)) Set.inter_subset_right
  have hp : 0 < u.weight x := he.symm ▸ one_pos
  have ha : Q.orbit ⟨i,x,hx⟩ ∈ u.saturation := by
    refine (u.mem_saturation _).mpr (u.active_iff.mpr ⟨x,u.supported _ hp.ne',hp,?_⟩)
    rw [h]
    exact ⟨𝟙 _⟩
  filter_upwards [(u.open_saturation S).eventually_mem ha] with v hv
  obtain ⟨⟨l,t,ht⟩,rfl,hact⟩ := hv
  obtain ⟨w,hw,_,a⟩ := u.active_iff.mp hact
  have hw' := hs hw
  refine ⟨w,hw'.1,hw'.2,Eq.symm ((Q.orbit_eq ⟨l,t,ht⟩ ⟨i,w,hw'.2⟩).mpr ?_)⟩
  change Nonempty (Q.curve l t ⟶ Q.curve u.target w) at a
  rwa [h] at a

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
