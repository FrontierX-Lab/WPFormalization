import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneGeometricCut
import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneSplitGlobalLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableLogarithmicUniformNativeH1

/-! The whole range of restriction sequences used by the Deligne
symbol follows from a single geometric split zero scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus
open scoped DirectSum

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {K : Type} [Field K] [IsAlgClosed K] {g n k d e : ℕ}
    (F : StableMarkedCurveFamily (pt K) g n)
local notation "A" => actualStableLogarithmicFiniteFrames_arbitraryBase F
local notation "q" => F.prestable.projection
local notation "X" => F.prestable.curve

variable {Y : Scheme.{0}} [Finite ↥Y] (f : Y ⟶ F.prestable.curve)
    [LocallyOfFiniteType (f ≫ F.prestable.projection)]
    (t : Sections F e) (h : Equation (opens F) (units F) f t)
    (r : Fin k ≃ ↥Y)
variable [CharZero K] [IsReduced Y] [IsClosedImmersion f]
    (hr : 2 < 2 * g + n)
    (ha : IsAffineOpen (actualZariskiLinePowerSections_nonvanishing (opens F) (units F) t))
    (hc : ∀ Z (hZ : Z ∈ irreducibleComponents F.prestable.curve),
      hZ.1.genericPoint ∈ actualZariskiLinePowerSections_nonvanishing (opens F) (units F) t)

include hr ha hc

set_option maxHeartbeats 1800000 in
-- The logarithmic line uses the same finite original frames in the cohomology theorem.
theorem exactness (d : ℕ) (hd : 2 ≤ d) : (cut F f t h r).Exact d where
  recover := recover F f t h r
  onto v := by
    let _ : IsProper q := F.prestable.proper
    let _ : Flat q := F.prestable.flat
    let _ : LocallyOfFinitePresentation q := F.prestable.lfp
    let _ : GeometricallyReduced q := F.prestable.reduced
    let _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian q
    let _ : IsReduced X := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian q
    have P : PrestableFieldFibre q g := by
      let p := pullback.fst q (𝟙 (pt K))
      have hp : p ≫ q = pullback.snd q (𝟙 _) := by
        rw [pullback.condition, Category.comp_id]
      have he : inv p ≫ pullback.snd q (𝟙 _) = q := by
        rw [← hp, IsIso.inv_hom_id_assoc]
      exact prestableFieldFibre_of_iso (F.prestable.geometricFibres K (𝟙 _)) (asIso p).symm he
    have hv := actualStableLogarithmicUniformNativeH1_zero_of_field F A hr d hd
    obtain ⟨s,hs,he⟩ := lift_all q (opens F) f (A).covers
      (actualStableCanonicalLogarithmicLine_arbitraryBase F) (A).frame P t h ha hc hv (v ∘ r.symm)
    refine ⟨s, hs, funext fun j => ?_⟩
    exact (he (r j)).trans (congrArg v (r.symm_apply_apply j))

theorem good : Symbol.Good (cut F f t h r) where
  regular := regular F f t h r
  exact d hd _ := exactness F f t h r hr ha hc d hd

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split
