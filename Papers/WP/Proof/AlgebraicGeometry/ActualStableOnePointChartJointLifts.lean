import Papers.WP.Proof.AlgebraicGeometry.ActualStableOnePointNormalizedEtaleCoverOverSchemes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedChartPullback

/-! Joint lifting to the two normalized genus-one chart schemes over any complex scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Polynomial

namespace WP.AlgebraicGeometry.MarkedCurves
open WeierstrassProjective

local notation "ground" => Spec (CommRingCat.of ℂ)
local notation "q" => actualOnePointNormalizedChartGround
local notation "G" => actualOnePointFixedNormalizedEtaleChart

variable {S : Scheme.{0}} (p : S ⟶ ground) (F : StableMarkedCurveFamily S 1 1)

/-- The original two representing maps have sections jointly after an étale cover. -/
theorem exists_actualStableOnePointChartJointLifts
    (Y : Bool → Over (pullback p q))
    (e : ∀ b, (actualStableChartComparison p q F (G b)).obj.RepresentableBy (Y b)) :
    ∃ U : Scheme.Cover.{0, 0} Scheme.etalePrecoverage S,
      ∀ i : U.I₀, ∃ (b : Bool) (k : U.X i ⟶ (Y b).left),
        k ≫ (Y b).hom ≫ pullback.fst p q = U.f i := by
  obtain ⟨U, hU⟩ := exists_actualStableOnePoint_fixedNormalizedEtaleCover_overScheme_overComplex p F
  refine ⟨U, ?_⟩
  intro i
  obtain ⟨b, t, ht, ⟨a⟩⟩ := hU i
  let d := actualStableChartPointEquiv p q F (G b) (U.f i) t ht.symm
  let k : Over.mk (pullback.lift (U.f i) t ht.symm) ⟶ Y b :=
    (e b).homEquiv.symm (d.symm a.hom)
  have h : k.left ≫ (Y b).hom = pullback.lift (U.f i) t ht.symm := Over.w k
  exact ⟨b, k.left, by rw [← Category.assoc, h, pullback.lift_fst]⟩

/-- The projections from both chart pullbacks are jointly surjective on every base. -/
theorem actualStableOnePointChartJointlySurjective
    (Y : Bool → Over (pullback p q))
    (e : ∀ b, (actualStableChartComparison p q F (G b)).obj.RepresentableBy (Y b))
    (s : S) : ∃ (b : Bool) (z : (Y b).left), ((Y b).hom ≫ pullback.fst p q) z = s := by
  obtain ⟨U, hU⟩ := exists_actualStableOnePointChartJointLifts p F Y e
  let V : Scheme.Cover.{0, 0} (Scheme.precoverage @Etale) S := U
  obtain ⟨i, x, rfl⟩ := V.exists_eq s
  obtain ⟨b, k, hk⟩ := hU i
  exact ⟨b, k x, congrArg (fun f : U.X i ⟶ S => f x) hk⟩

end WP.AlgebraicGeometry.MarkedCurves
