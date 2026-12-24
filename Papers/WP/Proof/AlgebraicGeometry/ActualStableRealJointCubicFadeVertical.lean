import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneTotalTransition
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetPositionFixed
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckMarkEquiv

/-! Analytic forgetting on the total space, including points away from the marked sections. -/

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

namespace Fibre.Position

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {U S W : Scheme.{0}} {a : E} {p : E → Point U} {q : E → Point W}

theorem points_precomp {D : Type} [NormedAddCommGroup D] [NormedSpace ℂ D]
    {f : D → E} {x : D} (hf : AnalyticAt ℂ f x)
    (ha : AnalyticPoints p (f x)) : AnalyticPoints (p ∘ f) x := by
  unfold AnalyticPoints RegularNear at *
  filter_upwards [hf.eventually_analyticAt,hf.continuousAt.eventually ha] with z hz hb r
  exact (hb r).comp hz

theorem etale_pair [IsAffine U] [IsAffine S] [IsAffine W] (u : U ⟶ S)
    (w : W ⟶ S) [Etale w] (hp : AnalyticPoints p a) (hq : AnalyticPoints q a)
    (he : ∀ᶠ t in 𝓝 a, p t ≫ u = q t ≫ w) :
    ∃ b : E → Point (pullback u w), AnalyticPoints b a ∧
      ∀ᶠ t in 𝓝 a, b t ≫ pullback.fst u w = p t ∧ b t ≫ pullback.snd u w = q t := by
  let y := pullback.lift (p a) (q a) he.self_of_nhds
  obtain ⟨b,hb⟩ := affine_lift (pullback.fst u w) hp
    (show y ≫ pullback.fst u w = p a from pullback.lift_fst _ _ _)
  obtain ⟨c,hc⟩ := affine_lift w (hp.comp u) he.self_of_nhds.symm
  have hq' : ∀ᶠ t in 𝓝 a, q t = c t := by
    apply hc.unique (p := id) (c := q) tendsto_id
    · exact fun r => ((show RegularNear _ a from hq).self_of_nhds r).continuousAt
    exact he.mono fun _ ht => ht.symm
  have hb' : ∀ᶠ t in 𝓝 a, b t ≫ pullback.snd u w = c t := by
    apply hc.unique (p := id) (c := fun t => b t ≫ pullback.snd u w) tendsto_id
    · intro r
      have h := hb.analytic.comp (pullback.snd u w)
      have ht := ((show RegularNear _ a from h).self_of_nhds r).continuousAt.tendsto
      dsimp only at ht
      rw [hb.at_center,show y ≫ pullback.snd u w = q a from pullback.lift_snd _ _ _] at ht
      exact ht
    filter_upwards [hb.projects] with t ht
    rw [Category.assoc,← pullback.condition,← Category.assoc,ht]
    rfl
  exact ⟨b,hb.analytic,(hb.projects.and (hb'.and hq')).mono
    fun _ h => ⟨h.1,h.2.1.trans h.2.2.symm⟩⟩

theorem open_read [IsAffine U] (u : U ⟶ S) (w : W ⟶ S) [IsOpenImmersion w]
    (hp : AnalyticPoints p a) {y : Point W} (he : p a ≫ u = y ≫ w) :
    ∃ b : E → Point W, AnalyticPoints b a ∧ b a = y ∧
      ∀ᶠ t in 𝓝 a, b t ≫ w = p t ≫ u := by
  let z := pullback.lift (p a) y he
  let L := pullback.fst u w
  let R := pullback.snd u w
  obtain ⟨A,hA,ht,_⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤)
    (x := z (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨s,hs⟩ := lift_affine_open (s := z) hA ht
  let m := hA.fromSpec
  have hm : s ≫ m ≫ L = p a := by rw [← Category.assoc,hs,pullback.lift_fst]
  obtain ⟨b,hb⟩ := affine_lift (m ≫ L) hp hm
  refine ⟨_,hb.analytic.comp (m ≫ R),?_,?_⟩
  · rw [hb.at_center,← Category.assoc,hs,pullback.lift_snd]
  filter_upwards [hb.projects] with t ht
  rw [Category.assoc,Category.assoc,← pullback.condition,← Category.assoc m,
    ← Category.assoc,ht]

end Fibre.Position

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre.Position

variable {W T S : Scheme.{0}} {q : S ⟶ k} {p : T ⟶ k}
    {G : StableMarkedCurveFamily S g n} {F : StableMarkedCurveFamily T g n}
    (L : MarkedChartSpan q p G F W) (w : k ⟶ W)
    {x : k ⟶ S} {y : k ⟶ T} (hx : w ≫ L.left = x) (hy : w ≫ L.right = y)
theorem reindexed_any (v : k ⟶ L.curve) (hv : v ≫ L.projection = w)
    (u : k ⟶ (cartesianStableFamily G x).prestable.curve)
    (hp : u ≫ pullback.snd G.prestable.projection x = 𝟙 _)
    (he : u ≫ pullback.fst G.prestable.projection x = v ≫ L.toLeft) :
    u ≫ (reindexed L w hx hy).iso.hom ≫ pullback.fst F.prestable.projection y =
      v ≫ L.toRight := by
  subst x y
  let I := L.reindex w
  let t := pullback.lift v (𝟙 k)
    (show v ≫ L.projection = 𝟙 _ ≫ w by
      rw [hv,Category.id_comp])
  have h : u ≫ I.leftCart.isoPullback.inv = t := by
    apply I.leftCart.hom_ext
    · rw [Category.assoc,I.leftCart.isoPullback_inv_fst]
      change u ≫ pullback.fst G.prestable.projection (w ≫ L.left) =
        t ≫ pullback.fst L.projection w ≫ L.toLeft
      rw [he,← Category.assoc t,pullback.lift_fst]
    rw [Category.assoc,I.leftCart.isoPullback_inv_snd]
    exact hp.trans (pullback.lift_snd _ _ _).symm
  change u ≫ (I.leftCart.isoPullback.inv ≫ I.rightCart.isoPullback.hom) ≫
    pullback.fst F.prestable.projection I.right = _
  rw [Category.assoc,I.rightCart.isoPullback_hom_fst,← Category.assoc,h]
  change t ≫ pullback.fst L.projection w ≫ L.toRight = _
  rw [← Category.assoc,pullback.lift_fst]

end Fibre.Position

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

def across {U : Scheme.{0}} (u : U ⟶ X) (w : U ⟶ (F i).chart.W)
    (h : u ≫ pr = w ≫ (F i).chart.span.left) : U ⟶ (F i).chart.span.curve := by
  let _ := reduced_piece Q i
  apply (F i).chart.span.leftCart.lift (u ≫ (drop hr (Q.family i)).c) w
  rw [Category.assoc,show (drop hr (Q.family i)).c ≫
    (old (stableSystem hr) Q i).family.prestable.projection = _ from (drop hr _).over_base,h]

open scoped Classical in
def total (x : Model e) (p : Point X) : Point (T) :=
  if h : p ≫ pr = (F i).point x ≫ (F i).chart.span.left then
    F.across i p ((F i).point x) h ≫ (F i).chart.span.toRight
  else (F i).point x ≫ F.position i

variable {x : Model e} (hx : x ∈ (Q i).coordinates.domain)

include hx in
theorem total_base (p : Point X) :
    F.total i x p ≫ r = (P (F.onIndex i)).coordinates.point (F.onChart i x) := by
  rw [total]
  split
  · rw [Category.assoc,show (L).span.toRight ≫ r = _ from (L).span.rightCart.w,
      ← Category.assoc,show F.across _ _ _ _ ≫ (L).span.projection = _ from
        (L).span.leftCart.lift_snd _ _ _,(F i).right _ hx]
    rfl
  rw [Category.assoc,position_base,(F i).right _ hx]
  rfl

theorem total_fibre (s : Point (Q.curve i x).prestable.curve)
    (hs : s ≫ (Q.curve i x).prestable.projection = 𝟙 _) :
    F.total i x (s ≫ pullback.fst (pr) ((Q i).coordinates.point x)) =
      s ≫ (F.fixed i hx (𝟙 _)).contract ≫
        pullback.fst (r) ((P (F.onIndex i)).coordinates.point (F.onChart i x)) := by
  let _ := reduced_piece Q i
  let B := F.fixed i hx (𝟙 _)
  let a := s ≫ B.c
  let p := s ≫ pullback.fst (pr) ((Q i).coordinates.point x)
  have hb : p ≫ pr = (F i).point x ≫ (L).span.left := by
    rw [show p = _ from rfl,Category.assoc,pullback.condition,← Category.assoc,
      show s ≫ pullback.snd (pr) _ = 𝟙 _ from hs,Category.id_comp,(F i).left _ hx]
  let v := F.across i p ((F i).point x) hb
  have hv : v ≫ (L).span.projection = (F i).point x := (L).span.leftCart.lift_snd _ _ _
  have hp : a ≫ pullback.snd (drop hr B.A).old.prestable.projection B.x = 𝟙 _ := by
    rw [show a = _ from rfl,Category.assoc,Lift.c,fibreMap_snd]
    exact hs
  have he : a ≫ pullback.fst (drop hr B.A).old.prestable.projection B.x =
      v ≫ (L).span.toLeft := by
    rw [show a = _ from rfl,Category.assoc,Lift.c,fibreMap_fst,← Category.assoc]
    exact ((L).span.leftCart.lift_fst _ _ _).symm
  rw [total,dite_eq_left hb]
  symm
  change s ≫ (B.c ≫ ((F.contracted i hx).iso.hom ≫ 𝟙 _)) ≫ _ = _
  rw [Category.comp_id,Category.assoc,← Category.assoc]
  exact reindexed_any (L).span ((F i).point x) ((F i).left _ hx) ((F i).right _ hx)
    v hv a hp he

end Projection
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
