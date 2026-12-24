import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyMarkTest

/-! Limits of analytic disks on stable marked families. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

open Filter _root_.Topology

variable {Y W : Scheme.{0}} {a : ℂ → Point X}
local notation "o" => IsLocalRing.closedPoint ℂ
open Sheet Metric
variable {I : Type} {L : Filter I} {F : I → ℂ → Point X} {P : Point X → Prop}
    {z : ℂ}

variable (C : StableMarkedCurveFamily Y g n)
local notation "π₀" => C.prestable.projection
local notation "T₀" => C.prestable.curve
local notation "σ₀" => C.prestable.marks


variable {D : I → ℂ → Point C.prestable.curve} {u : ℂ → Point C.prestable.curve}
    [L.NeBot] (h : Approaches (Ordinary C) D L u) {v : Point Y}
    (hv : ∀ w, u w ≫ C.prestable.projection = v)
include h hv

theorem unmarked [(T₀).IsSeparated] (z : ℂ) (i : Fin n) : u z ≠ v ≫ (σ₀) i := by
  intro he
  obtain ⟨U,s,hu,hs,_⟩ := actualStableMarkedIdeal_effectiveCartier_over_any_base C i
    (u z (o))
  let r := U.val.ι
  have hu' : Set.range (u z) ⊆ Set.range r := by
    rintro _ ⟨y,rfl⟩
    have : y = (o) := Subsingleton.elim _ _
    subst y
    exact ⟨⟨_,hu⟩,rfl⟩
  let t := IsOpenImmersion.lift r (u z) hu'
  have ht : t ≫ r = u z := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨b,hb,hb'⟩ := (h.analytic z).lift r ht
  let f (w : Point U.val.toScheme) := complexPointEval w (U.val.topIso.inv s)
  have hf (w : Point U.val.toScheme) : f w = 0 ↔ w ≫ r = ((w ≫ r) ≫ (π₀)) ≫ (σ₀) i := by
    rw [Category.assoc w]
    exact mark_eval C i U s hs w
  have h₀ : f (b z) = 0 := (hf _).mpr (by rw [hb'.self_of_nhds,hv,he])
  have hh : ∀ᶠ w in 𝓝 z, f (b w) = 0 := by
    apply h.omit r b hb' f h₀
    exact Eventually.of_forall fun y => ⟨point_self y _,fun d w _ hd => hd.self_of_nhds _,
      fun hy h₁ => hy.2 i ((hf _).mp h₁)⟩
  apply no_constant_germ h.analytic h.varies (p := v ≫ (σ₀) i) (x := z)
  filter_upwards [hb',hh] with w hw hw'
  have h' := (hf _).mp hw'
  rwa [hw,hv] at h'

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
