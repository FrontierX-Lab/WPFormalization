import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicManyCapRead

/-! Naturality of the pullback of a form under permutations fixing the forgotten mark. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

open JointCap
variable {m : ℕ}
open Drop
open Collision (stable_succ)
attribute [local instance] finiteType
variable (hr : 2 < 2 * g + n)

local notation "h₁" => stable_succ hr
local notation "h₂" => stable_succ h₁
local notation "d₁" => WP.dimension g (n + 1)
local notation "d₂" => WP.dimension g (n + 2)
local notation "J₁" => Index (families h₁)
local notation "J₂" => Index (families h₂)
local notation "V₁" => RealModel d₁
local notation "V₂" => RealModel d₂
local notation "c₁" => complexify d₁
local notation "c₂" => complexify d₂
local notation "Q₁" => source hr
local notation "Q₂" => source h₁
local notation "Y₁" => realDiagram (arrows hr)
local notation "Y₂" => realDiagram (arrows h₁)
local notation "F" => Drop.forget h₁

open Transfer Forget.Descent Physical OpenSmoothChartArrows WP.External WP.External.TopPairing

local notation "SW" => movedClosed (arrows h₁) (atlas h₂) h₂ (swapFresh n) 2
local notation "M₁" => MarkedMap.map (markedProjection h₁)
local notation "T₁" => promote (inside hr)

local notation "mv₁" ρ:max => movedClosed (arrows hr) (atlas h₁) h₁ ρ 2
local notation "mv₂" ρ:max => movedClosed (arrows h₁) (atlas h₂) h₂ (liftFix0 ρ) 2

open MeasureTheory

theorem smooth_move {D C : StableMarkedCurveFamily K g n} {ρ : Equiv.Perm (Fin n)}
    (e : D ⟶ relabelStableFamily C ρ) (hs : Smooth D.prestable.projection) :
    Smooth C.prestable.projection := smooth_of_iso (D := D) (C := C) hs e.iso e.hom_over

theorem regular_move (ρ : Equiv.Perm (Fin (n + 1))) (w : (Y₁).closedForms 2)
    {i : J₂} {x : V₂} (hx : x ∈ (Y₂).chart i) (hs : x ∈ smoothOpen h₂ i) :
    ((mv₂ ρ) (upper hr w)).val.val i x = (upper hr ((mv₁ ρ) w)).val.val i x := by
  obtain ⟨j,f,hf⟩ := across_exists (arrows h₁) (atlas h₂) h₂ (liftFix0 ρ) hx
  have h := hf.self_of_nhds
  obtain ⟨l,p,hp,hp',ep,dp⟩ := upper_read hr ((mv₁ ρ) w) hx
  obtain ⟨k,q,hq,hq',eq,dq⟩ := upper_read hr w h.2.1
  obtain ⟨r,b,hb⟩ := across_exists (arrows hr) (atlas h₁) h₁ ρ hp'
  have u := hb.self_of_nhds
  have ht : ∀ᶠ y in 𝓝 x, Nonempty ((Q₁).curve r (c₁ (b (p y))) ⟶
      (Q₁).curve k (c₁ (q (f y)))) := by
    filter_upwards [dp,h.1.continuousAt.eventually dq,h.2.2,(smooth_open h₂ i).mem_nhds hs,
      hp.continuousAt.eventually u.2.2] with y h₀ h₁' h₂' hs' hu
    have hy : Smooth ((Q₂).curve i (c₂ y)).prestable.projection := by
      rw [(inside h₁).same]
      exact hs'.2
    exact delete_transport (h₀ hy) (h₁' (smooth_move h₂'.some hy)) h₂'.some hu.some
  have he := agree (arrows hr) (f := b ∘ p) (h := q ∘ f) w.val
    (u.1.comp x hp) (hq.comp x h.1) u.2.1 hq' ht
  change movedValue (arrows h₁) (atlas h₂) h₂ (liftFix0 ρ) (upper hr w).val i x = _
  rw [moved_read _ _ _ _ _ hx h,eq,ep]
  have hz : ((mv₁ ρ) w).val.val l (p x) =
      (w.val.val r (b (p x))).compContinuousLinearMap (fderiv ℝ b (p x)) :=
    moved_read (arrows hr) (atlas h₁) h₁ ρ w.val hp' u
  rw [hz]
  rw [fderiv_comp x (u.1.differentiableAt (by simp)) (hp.differentiableAt (by simp)),
    fderiv_comp x (hq.differentiableAt (by simp)) (h.1.differentiableAt (by simp))] at he
  exact he.symm

theorem upper_moved (ρ : Equiv.Perm (Fin (n + 1))) (w : (Y₁).closedForms 2) :
    (mv₂ ρ) (upper hr w) = upper hr ((mv₁ ρ) w) := by
  let v := (mv₂ ρ) (upper hr w)
  let u := upper hr ((mv₁ ρ) w)
  apply Subtype.ext
  apply Subtype.ext
  funext i x
  by_cases hx : x ∈ (Y₂).chart i
  · by_contra h
    have hn := ((Y₂).chartOpen i).mem_nhds hx
    have hv := (v.val.property.1 i).continuousOn.continuousAt hn
    have hu := (u.val.property.1 i).continuousOn.continuousAt hn
    have hm : {y | y ∈ (Y₂).chart i ∧ v.val.val i y ≠ u.val.val i y} ∈ 𝓝 x :=
      Filter.inter_mem hn (
        ((hv.sub hu).eventually_ne (sub_ne_zero.mpr h)).mono fun _ h₀ => sub_ne_zero.mp h₀)
    obtain ⟨s,hp,hb⟩ := Metric.mem_nhds_iff.mp hm
    apply (Metric.measure_ball_pos volume x hp).ne'
    apply measure_mono_null (Set.Subset.trans hb ?_) (ae_iff.mp (Drop.ae_curve h₂ i))
    rintro y ⟨hy,he⟩ hs
    exact he (regular_move hr ρ w hy ⟨(inside h₁).sub i hy, hs ((inside h₁).sub i hy)⟩)
  exact (v.val.property.2.1 i x hx).trans (u.val.property.2.1 i x hx).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.ManyCap
