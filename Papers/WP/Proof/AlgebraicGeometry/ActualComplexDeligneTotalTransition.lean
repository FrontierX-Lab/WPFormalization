import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFamilyGerm

/-! A change of total-space coordinates respects the base parameter. -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


namespace System

variable {j : Index Y}
local notation "base" => StableMarkedFamilyOver.family (P.family j)
local notation "X" => PointedPrestableFamily.curve (StableMarkedCurveFamily.prestable base)
local notation "pr" => PointedPrestableFamily.projection (StableMarkedCurveFamily.prestable base)
local notation "Total" => Model d × ℂ
local notation "Place" => Point (X)
local notation "coords" => FramedChart.coordinates (P j)

theorem total_transition {U V : Scheme.{0}} [IsAffine U] [IsAffine V]
    (u : U ⟶ X) (v : V ⟶ X) [IsOpenImmersion v]
    (A : LocalChart (u ≫ pr ≫ (P.family j).ground) (d + 1))
    (B : LocalChart (v ≫ pr ≫ (P.family j).ground) (d + 1))
    {a b : Model (d + 1)} (ha : a ∈ A.domain) (hb : b ∈ B.domain)
    (he : A.point a ≫ u = B.point b ≫ v) :
    ∃ f : Model (d + 1) → Model (d + 1), AnalyticAt ℂ f a ∧ f a = b ∧
      ∀ᶠ t in 𝓝 a, B.point (f t) ≫ v = A.point t ≫ u := by
  obtain ⟨W,hW,l,r,c,hl,hc,hw⟩ :=
    Position.immersed_lift u (𝟙 _) v (A.analytic a ha)
      (Eventually.of_forall fun _ => ⟨_,(Category.comp_id _).symm⟩)
      (B.point b) (by rw [Category.comp_id]; exact he)
  rw [Category.comp_id] at hl
  let p := fun t => c t ≫ r
  have hp : AnalyticPoints p a := hc.comp r
  have hv : ∀ᶠ t in 𝓝 a, p t ≫ v = A.point t ≫ u := by
    filter_upwards [hw] with t ht
    rw [show p t = c t ≫ r from rfl, Category.assoc, ← hl, ← Category.assoc, ht]
  have hg : ∀ᶠ t in 𝓝 a, p t ≫ v ≫ pr ≫ (P.family j).ground = 𝟙 _ := by
    filter_upwards [hv,A.isOpen.eventually_mem ha] with t ht ht'
    rw [← Category.assoc,ht,Category.assoc]
    exact A.ground_eq ht'
  have h₀ : p a = B.point b := (cancel_mono v).mp (hv.self_of_nhds.trans he)
  refine ⟨fun t => B.read (p t),B.read_analytic hp,?_,?_⟩
  · change B.read (p a) = b
    rw [h₀,B.read_point hb]
  filter_upwards [B.recovers hp hg hb h₀,hv] with t ht ht'
  rw [← ht.2,ht']

variable {H J : Model d × ℂ → Point (P.family j).family.prestable.curve}
    {r s : Point (P.family j).family.prestable.curve → Model d × ℂ}
    {a b : Model d × ℂ}

local notation "G" => FamilyGerm (P := P) (j := j)

theorem FamilyGerm.transition (h : (G) H r a) (h' : (G) J s b) (e : H a = J b) :
    AnalyticAt ℂ (s ∘ H) a ∧ (s ∘ H) a = b ∧
      ∀ᶠ t in 𝓝 a, J ((s ∘ H) t) = H t ∧ ((s ∘ H) t).1 = t.1 := by
  obtain ⟨hd,_,U,hU,u,hu,A,p,_,ha,_,hc⟩ := h
  obtain ⟨hd',hr,V,hV,v,hv,B,q,hq,_,hb,hc'⟩ := h'
  obtain ⟨f,hf,he,hg⟩ := total_transition (P := P) (j := j) u v A B hc.self_of_nhds.1
    hc'.self_of_nhds.1 (hc.self_of_nhds.2.trans (e.trans hc'.self_of_nhds.2.symm))
  let T := q.symm ∘ f ∘ p
  have hi : AnalyticAt ℂ (f ∘ p) a := hf.comp ha
  have ht : AnalyticAt ℂ T a := by
    apply AnalyticAt.comp _ hi
    rw [Function.comp_apply,he]
    exact hb
  have ht₀ : T a = b := by
    rw [show T = ⇑q.symm ∘ f ∘ p from rfl,
      Function.comp_apply, Function.comp_apply,he,q.left_inv hq]
  have ht' := ht.continuousAt.tendsto
  rw [ht₀] at ht'
  have hm : (f ∘ p) a ∈ q.target := by rw [Function.comp_apply,he]; exact q.map_source hq
  have heq : ∀ᶠ t in 𝓝 a, J (T t) = H t := by
    filter_upwards [ht'.eventually hc',hc,ha.continuousAt.eventually hg,
      hi.continuousAt.eventually (q.open_target.eventually_mem hm)] with t ht hc₁ hf₁ hq₁
    have h₀ : q (T t) = f (p t) := q.right_inv hq₁
    rw [← ht.2,h₀,hf₁,hc₁.2]
  have hf' : T =ᶠ[𝓝 a] s ∘ H := by
    filter_upwards [heq,ht'.eventually hr] with t ht hr'
    rw [Function.comp_apply,← ht]
    exact hr'.symm
  refine ⟨ht.congr hf',hf'.eq_of_nhds.symm.trans ht₀,?_⟩
  filter_upwards [heq,hf',ht'.eventually hd',hd] with t ht he' h₁ h₂
  rw [← he']
  refine ⟨ht,(P j).coordinates.injOn h₁.1 h₂.1 ?_⟩
  rw [← h₁.2,← h₂.2,ht]

end System

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
