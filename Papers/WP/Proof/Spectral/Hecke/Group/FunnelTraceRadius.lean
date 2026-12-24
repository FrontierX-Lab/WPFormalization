import Papers.WP.Proof.Spectral.Hecke.Group.ActualTrimmedCoreDistance
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveRoots

/-! The literal waist trace has uniformly short lifts from its circle top. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Spectral.HeckeIndexTwoProof

open Set UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.BasedCarrier
open WP.V5.Spectral.FunnelPingPongProof WP.V5.Spectral.FunnelEnergyProof
open WP.V5.Spectral.NativeCorePI1Proof WP.V5.Spectral.MarkedTwoCuspProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped UpperHalfPlane MatrixGroups

private theorem periodic_axis_lift_near (Γ : Subgroup SL(2,ℝ))
    (a : ℝ→ℍ) (ha : Isometry a) (γ : Γ) (L : ℝ) (hL : 0<L)
    (hγ : ∀ t, (γ : SL(2,ℝ)) • a t=a (t+L)) (z₀ : ℍ)
    (h₀ : OrbitSurface.projection Γ z₀∈OrbitSurface.projection Γ '' range a)
    (p : OrbitSurface Γ) (hp : p∈OrbitSurface.projection Γ '' range a) :
    ∃ z : ℍ, OrbitSurface.projection Γ z=p ∧ dist z z₀≤L := by
  obtain ⟨_,⟨t₀,rfl⟩,h₁⟩ := h₀
  obtain ⟨δ,hδ⟩ := (OrbitSurface.projection_eq_iff Γ (a t₀) z₀).mp h₁
  obtain ⟨_,⟨t,rfl⟩,ht⟩ := hp
  let n : ℤ := ⌊(t-t₀)/L⌋
  let q := t-(n:ℝ)*L
  have hn : (n:ℝ)≤(t-t₀)/L := Int.floor_le _
  have hn' : (t-t₀)/L<(n:ℝ)+1 := Int.lt_floor_add_one _
  have hq₀ : t₀≤q := by
    have h := (le_div_iff₀ hL).mp hn
    dsimp only [q]
    linarith
  have hq₁ : q≤t₀+L := by
    have h := (div_lt_iff₀ hL).mp hn'
    dsimp only [q]
    linarith
  have hDeck : γ^(-n) • a t=a q := by
    change (γ : SL(2,ℝ))^(-n) • a t=a q
    rw [zpow_smul_axis _ _ L hγ]
    push_cast
    congr 1
    dsimp only [q]
    ring
  refine ⟨δ • a q,?_,?_⟩
  · rw [OrbitSurface.projection_smul,←hDeck,OrbitSurface.projection_smul,ht]
  · rw [←hδ,(OrbitSurface.isometry_action Γ δ).dist_eq,ha.dist_eq,Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hq₀)]
    linarith

/-- The physical funnel boundary of the same native model has genuine
lifts with radius at most the compact-core radius plus one waist period. -/
theorem actual_funnel_boundary_lift_log_distance
    (R : CofiniteSurfaceGroup) (P : PeripheralSystem R.val 3)
    (pants : ReferencePants R P 0) (x : Fin 1→ℝ) (hx : ∀ i,0<x i)
    (rho : MarkedRepresentation P (carrierBoundaryLengths 2 x))
    (hw : 3≤2*Real.cosh (x 0/4))
    (γ : actualFunnelGroup ⟨x 0,hx 0⟩)
    (hγ : 2 < |Matrix.trace (γ:SL(2,ℝ)).val|)
    (hL : translationLength (γ:SL(2,ℝ))=x 0)
    (hTrace : OrbitSurface.projection (actualFunnelGroup ⟨x 0,hx 0⟩) ''
      range (conjugateAxis (conjugator γ hγ)) =
        frontier (imageDomain (actualFunnelGroup ⟨x 0,hx 0⟩)
          (CoreCover.coreDomain (sourceParabolicAtWaist (x 0) (hx 0)).val.group))) :
    let w := 2*Real.cosh (x 0/4)
    let Γ := actualFunnelGroup ⟨x 0,hx 0⟩
    ∀ p ∈ OrbitSurface.projection Γ '' range (conjugateAxis (conjugator γ hγ)),
      ∃ z : ℍ, OrbitSurface.projection Γ z=p ∧
        dist z UpperHalfPlane.I≤Real.log 36+6*Real.log w := by
  dsimp only
  let s : Waist := ⟨x 0,hx 0⟩
  let w := 2*Real.cosh (s.val/4)
  let Γ := actualFunnelGroup s
  let Λ := sourceParabolicAtWaist s.val s.property
  let C := CoreCover.coreDomain Λ.val.group
  let r := Real.sqrt (w^2/4-1)
  have hw₀ : 0<w := by linarith
  have hr₀ : 0<w^2/4-1 := by nlinarith [hw, sq_nonneg (w-3)]
  have hr : 0<r := Real.sqrt_pos.mpr hr₀
  have hrSq : r^2=w^2/4-1 := Real.sq_sqrt hr₀.le
  let z₀ : ℍ := ⟨⟨w/2,r⟩,hr⟩
  have hSide : z₀∈axisSet (QuotientGroup.mk (parabolicA w*parabolicB w) : PSL2) := by
    rw [actual_AB_axis_semicircle w (by linarith)]
    change (w/2-w/2)^2+r^2=w^2/4-1
    rw [sub_self,zero_pow (by norm_num : (2:ℕ)≠0),zero_add,hrSq]
  have hz₀ : z₀∈frontier C := actual_AB_core_frontier R P pants x hx rho hSide
  have hz₀' : OrbitSurface.projection Γ z₀∈OrbitSurface.projection Γ ''
      range (conjugateAxis (conjugator γ hγ)) := by
    rw [hTrace]
    change z₀∈OrbitSurface.projection Γ ⁻¹' frontier (imageDomain Γ C)
    rw [preimage_frontier Γ C (lift_core_invariant Λ (literalWaistLift s))]
    exact hz₀
  have hb : dist z₀ UpperHalfPlane.I≤Real.log 36+2*Real.log w := by
    apply hecke_truncated_rectangle_dist_I w hw z₀
    · change |w/2|≤w/2
      rw [abs_of_nonneg (by positivity)]
    · change 1/2≤r
      apply (sq_le_sq₀ (by norm_num : 0≤(1:ℝ)/2) hr.le).mp
      rw [hrSq]
      nlinarith [show 9≤w^2 by nlinarith [hw,sq_nonneg (w-3)]]
    · change r≤4*w
      apply (sq_le_sq₀ hr.le (by positivity : 0≤4*w)).mp
      rw [hrSq]
      nlinarith
  have hS : s.val≤4*Real.log w := by
    have h₁ : Real.exp (s.val/4)≤w := by
      change Real.exp (s.val/4)≤2*Real.cosh (s.val/4)
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(s.val/4))]
    have h₂ := Real.log_le_log (Real.exp_pos _) h₁
    rw [Real.log_exp] at h₂
    linarith
  intro p hp
  let a := hyperbolicAxis (γ : SL(2,ℝ)) hγ
  have hA (t : ℝ) : (γ : SL(2,ℝ)) • a t=a (t+s.val) := by
    have h := hyperbolicAxis_translates (γ : SL(2,ℝ)) hγ t
    rwa [hL] at h
  obtain ⟨z,hp',hz⟩ := periodic_axis_lift_near Γ a (isometry_hyperbolicAxis _ hγ)
    γ s.val s.property hA z₀ hz₀' p hp
  exact ⟨z,hp',by linarith [dist_triangle z z₀ UpperHalfPlane.I]⟩

end WP.V5.Spectral.HeckeIndexTwoProof
