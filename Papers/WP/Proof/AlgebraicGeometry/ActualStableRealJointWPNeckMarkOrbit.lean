import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkCoordinate

/-! A short based waist turns once when the extra point moves once in the old surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set Function
open scoped Topology ContDiff Manifold UpperHalfPlane

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.Geometry.Prestable ComplexEtale Forget Forget.Fibre Pieces
open Collision (stable_succ)
open Surface Realizable Physical.Holonomy.Goldman.Periods.Filling
open Surface.Sphere.Monodromy.DiskTurn

namespace Drop

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
local notation "h₁" => stable_succ hr
local notation "F" => forget hr
local notation "Q" => source hr
local notation "P" => domains hr
local notation "V" => Model (WP.dimension g (n + 1))
local notation "R₀" => complexify (WP.dimension g (n + 1))

variable {C : StableMarkedCurveFamily k₀ g n} [Smooth C.prestable.projection]

open WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.BorderedWP WP.V5.Local.WPSource
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.BoundaryRelabelProposal
open Physical Physical.Origin Physical.Surgery Physical.Holonomy.Goldman.Periods Reflection
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.CircleLift
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "β" => Deck (Subtype.val (R₁))
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "Δ" r:max => linearGroup (BorderedWP.markedImage r)
local notation "op" r:max =>
  oldPoint (Δ r) ∘ WP.Geometry.HyperbolicModel.OrbitSurface.projection (Δ r)
local notation "D₀" => ball (0 : ℂ) 1
local notation "M₀" => Surface hr C

open Surface.Sphere.Monodromy WP.Topology.PlanarJordanBridge
variable (φ : ℂ → Surface hr C) (t : Fin n) (ht : φ 0 = Surface.marked hr t)
    (hi : InjOn φ (ball (0 : ℂ) 1))
    (hm : ∀ w ∈ ball (0 : ℂ) 1, ∀ j, φ w = Surface.marked hr j → w = 0 ∧ j = t)
    (hφ : ∀ w ∈ ball (0 : ℂ) 1, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω φ w)

include ht hi hm hφ
set_option maxHeartbeats 900000 in
-- Identify the physical marking in the stabilized curve before comparing twist periods.
theorem mark_orbit :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (y : ℂ), y ∈ D₀ → y ≠ 0 →
      ∀ (B : Lift hr C) [Smooth B.source.prestable.projection], B.point = (φ y).point →
      ∀ (u : Raw) (e : UniformizedBy h₁ B.source u)
        (D : ReferencePants (R₁) (P₁) g) (j : Fin (WP.dimension g (n + 1))),
        BasedWaist D j 0 t.succ → physicalLength (u.val.hom (D.axis j).deck) < ε →
      ∃ (w : Circle → ℂ) (hc : Continuous w) (hn : ∀ z, w z ≠ 0) (J : ℝ → M₀ ≃ₜ M₀)
        (l : ℍ ≃ₜ ℍ),
        w (circleParam 0) = y ∧ (∀ z, w z ∈ D₀) ∧ Surface.Sphere.Monodromy.turn w hc hn = 1 ∧
        Continuous (fun v : ℝ × M₀ => J v.1 v.2) ∧ (∀ x, J 0 x = x) ∧
        (∀ s, J s (φ y) = φ (w (circleParam s))) ∧
        (∀ i s, J s (Surface.marked hr i) = Surface.marked hr i) ∧
        (∀ z, forgetPoint hr B (e.choose.symm ((op u) (l z))) =
          J 1 (forgetPoint hr B (e.choose.symm ((op u) z)))) ∧
        ∃ A' : MulAut β, GeometricMarkingChange (P₁) A' ∧
          ∃ v : Raw, toModuli u = toModuli v ∧ (∀ d, v.val.hom d = u.val.hom (A' d)) ∧
            (∀ d z, l (u.val.hom d • z) = v.val.hom d • l z) ∧
            ∀ (T : BorderedWP.ClassicalFNCoordinates D 0) (r : MulAut β) (κ : Raw → Raw)
              (hκ : ∀ (s : Raw) b, (κ s).val.hom b = reflectingPSL (s.val.hom (r b))),
              CuffReversal D r →
                let X := classReflection r κ hκ (toMarkedClass u)
                let Y := classReflection r κ hκ (toMarkedClass v)
                Y = waistTurn T j 1 X := by
  have hU : φ '' D₀ ∈ 𝓝 (Surface.marked hr t) := by
    rw [← ht,← (disk_inverse φ hi hφ 0 (mem_ball_self one_pos)).1]
    exact image_mem_map (ball_mem_nhds _ one_pos)
  obtain ⟨ε,hε,h⟩ := short_local hr C t (φ '' D₀) hU
  refine ⟨ε,hε,?_⟩
  intro y hy hn B hB hp u e D j hw hlen
  obtain ⟨K,hK,hK',he⟩ := old_coordinate hr B u e hp
  have h₀ : K (φ 0) = markedCentre u t.succ := by rw [ht,hK']
  have hpair (z) (hz : z ∈ D₀) (i : Fin (n + 1)) (hi : K (φ z) = markedCentre u i) :
      z = 0 ∨ z = y := by
    rcases Fin.eq_zero_or_eq_succ i with h | ⟨k,rfl⟩
    · subst i
      exact Or.inr (‹InjOn φ _› hz hy (K.injective (hi.trans hK.symm)))
    exact Or.inl (hm z hz k (K.injective (hi.trans (hK' k).symm))).1
  have hmin (z : ℍ)
      (hz : dist z (u.val.hom (D.axis j).deck • z) = physicalLength (u.val.hom (D.axis j).deck)) :
      K.symm ((op u) z) ∈ φ '' D₀ := by
    obtain ⟨b,hb,hb'⟩ := hw
    rw [he]
    exact h B u e ((P₁).generator 0) b ⟨1,Or.inl (by simp)⟩ hb z
      (by rw [← hb',hz]; exact hlen)
  obtain ⟨w,hc,hw',J,l,hclose,hinside,hturn,hcont,hstart,hmove,hfix,_,hl,H⟩ :=
    physical_orbit φ D j u K hi hφ hy hn t.succ 0 h₀ hK hpair hmin
  refine ⟨w,hc,hw',J,l,hclose,hinside,hturn,hcont,hstart,hmove,?_,?_,H⟩
  · intro i
    have hE : K.symm (markedCentre u i.succ) = Surface.marked hr i := by
      rw [← hK',K.symm_apply_apply]
    rw [← hE]
    exact hfix i.succ (fun h => hn (hm y hy i (h.symm.trans hE)).1)
  intro z
  rw [← he,← he]
  exact hl z

end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
