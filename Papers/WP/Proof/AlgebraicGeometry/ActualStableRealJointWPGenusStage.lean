import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPGenusPair

/-! Transport analytic families of ordinary points along a chart comparison. -/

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

variable {g n : ℕ} {S T W V : Scheme.{0}} {s : S ⟶ k₀} {t : T ⟶ k₀}
    {G : StableMarkedCurveFamily S g n} {F : StableMarkedCurveFamily T g n}
    (L : MarkedChartSpan s t G F W) [IsAffine S] [IsAffine W] [IsAffine V]
    [Etale L.left] (u : V ⟶ G.prestable.curve)

theorem stage {p : E} {a : E → Point V} {b : E → Point W}
    (ha : AnalyticPoints a p) (hb : AnalyticPoints b p)
    (hp : ∀ᶠ z in 𝓝 p, a z ≫ u ≫ G.prestable.projection = b z ≫ L.left) :
    ∃ (U : Scheme.{0}) (_ : IsAffine U) (v : U ⟶ F.prestable.curve) (c : E → Point U),
      AnalyticPoints c p ∧ ∀ᶠ z in 𝓝 p,
        c z ≫ v ≫ F.prestable.projection = b z ≫ L.right ∧
        ∀ {x : k₀ ⟶ S} {y : k₀ ⟶ T} (hx : b z ≫ L.left = x) (hy : b z ≫ L.right = y)
          (q : Point (cartesianStableFamily G x).prestable.curve),
          q ≫ pullback.snd G.prestable.projection x = 𝟙 _ →
          q ≫ pullback.fst G.prestable.projection x = a z ≫ u →
          q ≫ (Position.reindexed L (b z) hx hy).iso.hom ≫
            pullback.fst F.prestable.projection y = c z ≫ v := by
  let f := u ≫ G.prestable.projection
  obtain ⟨c,hc,he⟩ := paired_points f L.left ha hb hp
  let i := pullback.fst f L.left
  let j := pullback.snd f L.left
  have h : (i ≫ u) ≫ G.prestable.projection = j ≫ L.left :=
    (Category.assoc _ _ _).trans pullback.condition
  let r := L.leftCart.lift _ _ h
  have hl : r ≫ L.toLeft = i ≫ u := L.leftCart.lift_fst _ _ _
  have hr : r ≫ L.projection = j := L.leftCart.lift_snd _ _ _
  refine ⟨_, inferInstance, r ≫ L.toRight, c, hc, ?_⟩
  filter_upwards [he] with z hz
  have ht : (c z ≫ r) ≫ L.projection = b z := by rw [Category.assoc,hr]; exact hz.2
  constructor
  · rw [Category.assoc,L.rightCart.w,← Category.assoc r,← Category.assoc,
      ← Category.assoc,ht]
  intro x y hx hy q hq hs
  rw [← Category.assoc (c z)]
  apply Position.reindexed_single L (b z) hx hy _ ht q hq
  rw [Category.assoc,hl,← Category.assoc]
  exact hs.trans (congrArg (· ≫ u) hz.1.symm)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Genus
