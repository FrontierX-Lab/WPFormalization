import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapChain

/-! The pullback from the twofold deletion is unchanged under exchange, including nodal fibres. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.Geometry.Prestable WP.Geometry.Cohomology ComplexEtale Pieces StableMarkedFamilyOver
open Forget Clutch.Contract Forget.Tail Filter
open scoped _root_.Topology ContDiff

local notation "K" => Spec (CommRingCat.of ℂ)
local notation "o" => IsLocalRing.closedPoint ℂ

variable {g n : ℕ}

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

local notation "Y₀" => realDiagram (comparisons hr)
local notation "M₀" => MarkedMap.map (markedProjection hr)
local notation "d₀" => WP.dimension g n
local notation "V₀" => RealModel d₀
local notation "c₀" => complexify d₀
local notation "J₀" => Index (families hr)
local notation "Q₀" => domains hr

open MeasureTheory



theorem smooth_exchange {D C : StableMarkedCurveFamily K g (n + 2)}
    (e : D ⟶ relabelStableFamily C (swapFresh n)) (hs : Smooth D.prestable.projection) :
    Smooth C.prestable.projection := smooth_of_iso (D := D) (C := C) hs e.iso e.hom_over

theorem pointwise_delete {i j : J₂} {x : V₂} {f : V₂ → V₂}
    (hs : x ∈ smoothOpen h₂ i) (h : Across (arrows h₁) (swapFresh n) i j f x)
    {p q : V₂ → V₀} {l m : J₀}
    (dp : ∀ᶠ y in 𝓝 x, Smooth ((Q₂).curve i (c₂ y)).prestable.projection →
      deletesTwo ((Q₂).curve i (c₂ y)) ((Q₀).curve l (c₀ (p y))))
    (dq : ∀ᶠ y in 𝓝 (f x), Smooth ((Q₂).curve j (c₂ y)).prestable.projection →
      deletesTwo ((Q₂).curve j (c₂ y)) ((Q₀).curve m (c₀ (q y)))) :
    ∀ᶠ y in 𝓝 x, Nonempty ((Q₀).curve l (c₀ (p y)) ⟶ (Q₀).curve m (c₀ (q (f y)))) := by
  filter_upwards [dp,h.1.continuousAt.eventually dq,h.2.2,(smooth_open h₂ i).mem_nhds hs]
    with y h₀ h₁' h₂' hs'
  have hy : Smooth ((Q₂).curve i (c₂ y)).prestable.projection := by
    rw [(inside h₁).same]
    exact hs'.2
  let e := h₂'.some
  exact deletesTwo.exchange (h₀ hy) (h₁' (smooth_exchange e hy)) e

theorem both_regular (w : (Y₀).closedForms 2) {i : J₂} {x : V₂}
    (hx : x ∈ (Y₂).chart i) (hs : x ∈ smoothOpen h₂ i) :
    ((SW) (both hr w)).val.val i x = (both hr w).val.val i x := by
  obtain ⟨j,f,hf⟩ := across_exists (arrows h₁) (atlas h₂) h₂ (swapFresh n) hx
  have h := hf.self_of_nhds
  obtain ⟨l,p,hp,hp',ep,dp⟩ := both_read hr w hx
  obtain ⟨m,q,hq,hq',eq,dq⟩ := both_read hr w h.2.1
  have he := agree (comparisons hr) (h := q ∘ f) w.val hp (hq.comp x h.1) hp' hq'
    (pointwise_delete hr hs h dp dq)
  change movedValue (arrows h₁) (atlas h₂) h₂ (swapFresh n) (both hr w).val i x = _
  rw [moved_read _ _ _ _ _ hx h, eq,ep, he,
    fderiv_comp x (hq.differentiableAt (by simp)) (h.1.differentiableAt (by simp))]
  rfl

theorem both_fixed (w : (Y₀).closedForms 2) : (SW) (both hr w) = both hr w := by
  let v := (SW) (both hr w)
  let u := both hr w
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
    exact he (both_regular hr w hy ⟨(inside h₁).sub i hy, hs ((inside h₁).sub i hy)⟩)
  exact (v.val.property.2.1 i x hx).trans (u.val.property.2.1 i x hx).symm

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
