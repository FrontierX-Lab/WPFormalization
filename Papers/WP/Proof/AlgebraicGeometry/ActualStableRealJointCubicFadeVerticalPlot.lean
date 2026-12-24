import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicFadeVertical

/-! Local analytic coordinates for the actual contraction on the entire fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract
local notation "k" => Spec (CommRingCat.of ℂ)
variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
namespace Projection

open Fibre Fibre.Position
open Tail SepTree.Cutting

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)

local notation "L" => Landing.chart (F i)
local notation "X" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Q.family i)))
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Q.family i)))
local notation "T" => PointedPrestableFamily.curve
  (StableMarkedCurveFamily.prestable
    (StableMarkedFamilyOver.family (P.family (onIndex F i))))
local notation "r" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable
    (StableMarkedFamilyOver.family (P.family (onIndex F i))))
variable {x : Model e}
theorem total_on {U : Scheme.{0}} (u : U ⟶ X) (w : U ⟶ (F i).chart.W)
    (h : u ≫ pr = w ≫ (F i).chart.span.left) (b : Point U)
    (hb : b ≫ w = (F i).point x) :
    b ≫ F.across i u w h ≫ (L).span.toRight = F.total i x (b ≫ u) := by
  let _ := reduced_piece Q i
  have he : (b ≫ u) ≫ pr = (F i).point x ≫ (L).span.left := by
    rw [Category.assoc,h,← Category.assoc,hb]
  rw [total,dite_eq_left he,← Category.assoc]
  congr 1
  apply (L).span.leftCart.hom_ext
  · rw [Category.assoc,across,across,IsPullback.lift_fst,IsPullback.lift_fst,Category.assoc]
  rw [Category.assoc,across,across,IsPullback.lift_snd,IsPullback.lift_snd,hb]

variable {H : Model e × ℂ → Point (Q.family i).family.prestable.curve}
    {s : Point (Q.family i).family.prestable.curve → Model e × ℂ} {a : Model e × ℂ}

theorem total_plot (h : System.FamilyGerm (P := Q) (j := i) H s a) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (u : U ⟶ T) (b : Model e × ℂ → Point U),
      AnalyticPoints b a ∧ ∀ᶠ t in 𝓝 a, b t ≫ u = F.total i t.1 (H t) := by
  obtain ⟨hd,_,U,hU,u,hu,A,p,_,ha,_,hc⟩ := h
  let ℓ := (L).span.left
  have hp := points_precomp ha (A.analytic _ hc.self_of_nhds.1)
  have hq : AnalyticPoints ((F i).point ∘ Prod.fst) a :=
    points_precomp analyticAt_fst ((F i).regular _ hd.self_of_nhds.1)
  have he : ∀ᶠ t in 𝓝 a, A.point (p t) ≫ u ≫ pr = (F i).point t.1 ≫ ℓ := by
    filter_upwards [hd,hc] with t ht ht'
    rw [← Category.assoc,ht'.2,ht.2,(F i).left _ ht.1]
  obtain ⟨b,hb,hb'⟩ := etale_pair (u ≫ pr) ℓ hp hq he
  let v := pullback.fst (u ≫ pr) ℓ
  let w := pullback.snd (u ≫ pr) ℓ
  have hw : (v ≫ u) ≫ pr = w ≫ ℓ := (Category.assoc _ _ _).trans pullback.condition
  refine ⟨_,inferInstance,F.across i (v ≫ u) w hw ≫ (L).span.toRight,b,hb,?_⟩
  filter_upwards [hb',hc] with t ht ht'
  rw [F.total_on i (v ≫ u) w hw (x := t.1) (b t) ht.2,← Category.assoc,
    show b t ≫ v = A.point (p t) from ht.1,ht'.2]

def image (H : Model e × ℂ → Point X) (t : Model e × ℂ) : Point T :=
  F.total i t.1 (H t)

variable {J : Model d × ℂ → Point (P.family (F.onIndex i)).family.prestable.curve}
    {c : Point (P.family (F.onIndex i)).family.prestable.curve → Model d × ℂ}
    {b : Model d × ℂ}

theorem image_germ (h : System.FamilyGerm (P := Q) (j := i) H s a)
    (h' : System.FamilyGerm (P := P) (j := F.onIndex i) J c b)
    (e₀ : F.image i H a = J b) :
    AnalyticAt ℂ (c ∘ F.image i H) a ∧ (c ∘ F.image i H) a = b ∧
      ∀ᶠ t in 𝓝 a, J ((c ∘ F.image i H) t) = F.image i H t ∧
        ((c ∘ F.image i H) t).1 = F.onChart i t.1 := by
  obtain ⟨U,hU,u,v,hv,hv'⟩ := F.total_plot i h
  obtain ⟨hd,hr',W,hW,w,hw,B,q,hq,_,hb,hc⟩ := h'
  obtain ⟨p,hp,hp₀,he⟩ := open_read u w hv
    (hv'.self_of_nhds.trans (e₀.trans hc.self_of_nhds.2.symm))
  have hg : ∀ᶠ t in 𝓝 a, p t ≫ w ≫ r ≫ (P.family (F.onIndex i)).ground = 𝟙 _ := by
    filter_upwards [h.1,he,hv'] with t ht ht₁ ht₂
    rw [← Category.assoc,ht₁,ht₂,← Category.assoc,F.total_base i ht.1]
    exact (P (F.onIndex i)).coordinates.ground_eq (F.mapsChart i ht.1)
  let f := fun t => B.read (p t)
  have hf : AnalyticAt ℂ f a := B.read_analytic hp
  have he₀ : f a = q b := by
    rw [show f a = B.read (p a) from rfl,hp₀,B.read_point hc.self_of_nhds.1]
  let R := q.symm ∘ f
  have ht : AnalyticAt ℂ R a := by
    apply AnalyticAt.comp _ hf
    rw [he₀]
    exact hb
  have ht₀ : R a = b := by
    rw [show R = ⇑q.symm ∘ f from rfl,Function.comp_apply,he₀,q.left_inv hq]
  have ht' := ht.continuousAt.tendsto
  rw [ht₀] at ht'
  have hm : f a ∈ q.target := by rw [he₀]; exact q.map_source hq
  have heq : ∀ᶠ t in 𝓝 a, J (R t) = F.image i H t := by
    filter_upwards [ht'.eventually hc,B.recovers hp hg hc.self_of_nhds.1 hp₀,he,hv',
      hf.continuousAt.eventually (q.open_target.eventually_mem hm)] with t hu hv₁ hf₁ hv₂ hq₁
    have h₀ : q (R t) = B.read (p t) := q.right_inv hq₁
    rw [← hu.2,h₀,← hv₁.2,hf₁,hv₂]
    rfl
  have hf' : R =ᶠ[𝓝 a] c ∘ F.image i H := by
    filter_upwards [heq,ht'.eventually hr'] with t ht₁ h₁
    rw [Function.comp_apply,← ht₁]
    exact h₁.symm
  refine ⟨ht.congr hf',hf'.eq_of_nhds.symm.trans ht₀,?_⟩
  filter_upwards [heq,hf',ht'.eventually hd,h.1] with t ht₁ he' h₁ h₂
  rw [← he']
  refine ⟨ht₁,(P (F.onIndex i)).coordinates.injOn h₁.1 (F.mapsChart i h₂.1) ?_⟩
  rw [← h₁.2,ht₁]
  exact F.total_base i h₂.1 _

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
