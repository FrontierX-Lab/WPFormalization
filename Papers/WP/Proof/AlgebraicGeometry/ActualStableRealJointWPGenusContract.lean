import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusStage

/-! Contract an analytic family and identify each restricted morphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric Set
open scoped ContDiff Topology
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus

open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre

local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]


open WP.Geometry.Cohomology Pieces StableMarkedFamilyOver Clutch.Contract
open Tail SepTree.Cutting

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    (F : Projection (stableSystem hr) Q P) (i : Index Z)
    {V : Scheme.{0}} [IsAffine V] (u : V ⟶ (Q.family i).family.prestable.curve)
local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (Q.family i)))
local notation "J" => Projection.onIndex F i
local notation "σ" z:max => LocalChart.point (FramedChart.coordinates (Q i)) z
local notation "τ" z:max => LocalChart.point (FramedChart.coordinates (P J)) (F.onChart i z)

theorem contract_stage {p : E} {a : E → Point V} {t : E → Model e}
    (ha : AnalyticPoints a p) (ht : AnalyticAt ℂ t p) (h₀ : t p ∈ (Q i).coordinates.domain)
    (hp : ∀ᶠ z in 𝓝 p, a z ≫ u ≫ pr = σ(t z)) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (v : U ⟶ (P.family J).family.prestable.curve)
      (c : E → Point U), AnalyticPoints c p ∧ ∀ᶠ z in 𝓝 p,
        c z ≫ v ≫ (P.family J).family.prestable.projection = τ(t z) ∧
        ∀ (hy : t z ∈ (Q i).coordinates.domain)
          (q : Point (Q.curve i (t z)).prestable.curve),
          q ≫ pullback.snd pr (σ(t z)) = 𝟙 _ →
          q ≫ pullback.fst pr (σ(t z)) = a z ≫ u →
          let B := F.fixed i hy (𝟙 _)
          q ≫ B.contract ≫ pullback.fst (P.family J).family.prestable.projection (τ(t z)) =
            c z ≫ v := by
  let _ := reduced_piece Q i
  let C := drop hr (Q.family i)
  let b := (F i).point ∘ t
  have hb : AnalyticPoints b p := by
    filter_upwards [ht.eventually_analyticAt,ht.continuousAt.eventually
      ((F i).regular _ h₀)] with z hz h u'
    exact (h u').comp hz
  let L := (F i).chart.span
  have he : ∀ᶠ z in 𝓝 p, a z ≫ (u ≫ C.c) ≫ C.old.prestable.projection = b z ≫ L.left := by
    filter_upwards [hp,ht.continuousAt.eventually ((Q i).coordinates.isOpen.eventually_mem h₀)]
      with z hz h
    rw [Category.assoc,C.over_base,hz]
    exact ((F i).left _ h).symm
  obtain ⟨U,hU,v,c,hc,hv⟩ := stage L (u ≫ C.c) ha hb he
  refine ⟨U,hU,v,c,hc,?_⟩
  filter_upwards [hv,ht.continuousAt.eventually ((Q i).coordinates.isOpen.eventually_mem h₀)]
    with z hz hy
  refine ⟨hz.1.trans ((F i).right _ hy),?_⟩
  intro h q hq hs
  let B := F.fixed i h (𝟙 _)
  have h₁ : (q ≫ B.c) ≫ pullback.snd C.old.prestable.projection (σ(t z)) = 𝟙 _ := by
    rw [Category.assoc]
    exact (congrArg (q ≫ ·) (fibreMap_snd B.x (drop hr B.A).c
      (drop hr B.A).over_base)).trans hq
  have h₂ : (q ≫ B.c) ≫ pullback.fst C.old.prestable.projection (σ(t z)) =
      a z ≫ u ≫ C.c := by
    rw [Category.assoc]
    refine (congrArg (q ≫ ·) (fibreMap_fst B.x (drop hr B.A).c
      (drop hr B.A).over_base)).trans ?_
    change q ≫ pullback.fst pr (σ(t z)) ≫ C.c = _
    rw [← Category.assoc,hs,Category.assoc]
  have h' := hz.2 ((F i).left _ h) ((F i).right _ h) (q ≫ B.c) h₁ h₂
  rw [Category.assoc] at h'
  change q ≫ (B.c ≫ (F.contracted i h).iso.hom ≫ 𝟙 _) ≫ _ = _
  rw [Category.comp_id,Category.assoc]
  exact h'

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus
