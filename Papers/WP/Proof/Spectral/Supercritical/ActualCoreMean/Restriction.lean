import Papers.WP.Proof.Spectral.Supercritical.ActualCoreMean.Native

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.ActualCoreMean
open WP.RandomGeometry WP.Critical
open Set MeasureTheory WP.V5.Stage1.FermiCollar WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut GlobalFactory
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H)(T:MulticurveTopology.{u,v,w,z} G H)(AC:AmbientCurveCompatibility A T)
    {g n k:ℕ}(o:T.Orbit g n k)(X:G.Moduli g n (fun _=>0))
    (kappa:Fin k→ H.Primitive g n X)(ho:T.orbitMem o X kappa)
    (l:SL2Lift (sourceDeck (A.model g n X).surface))
local notation "B"=>A.model g n X
local notation "hc"=>AC.complete_domain g n X
local instance coreRestrictionDiscrete : DiscreteTopology l.group:=source_lift_discrete (B).surface l
local instance coreRestrictionFree : IsCancelSMul l.group ℍ:=source_lift_free (B).surface l
local notation "F"=>cutClasses (BorderedGeometry.surface (A.model g n X)) hc
  (BorderedGeometry.curves (A.model g n X)) l (physicalCut A X kappa)




/-- The genuine original complete-cut measure-preserving map gives the
actual masked L2 restriction of EVERY ambient L2 class. -/
theorem nativeMaskedPullback_memLp (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ) (v : Fin (T.cut o).components)
    (u : Lp ℂ 2 (OrbitSurface.area l.group)) :
    MemLp (u ∘ closedPieceAmbientMap l.group F (p v)) 2
      (nativeMaskedMeasure A T AC o X kappa l p b v) :=
  (actual_closed_cut_memLp l.group F (p v) (hp v) (Lp.memLp u)).mono_measure Measure.restrict_le_self

theorem nativeMaskedPullback_quasiMeasurePreserving
    (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ) (v : Fin (T.cut o).components) :
    Measure.QuasiMeasurePreserving (closedPieceAmbientMap l.group F (p v))
      (nativeMaskedMeasure A T AC o X kappa l p b v) (OrbitSurface.area l.group) :=
  ((actual_closed_cut_measurePreserving l.group F (p v) (hp v)).quasiMeasurePreserving.mono_right
    Measure.absolutelyContinuous_restrict).mono_left Measure.absolutelyContinuous_restrict

/-- A true complex-linear map on ambient L2 EQUIVALENCE CLASSES, not on
arbitrarily chosen point representatives. -/
def nativeMaskedRestriction (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ) (v : Fin (T.cut o).components) :
    Lp ℂ 2 (OrbitSurface.area l.group) →ₗ[ℂ]
      Lp ℂ 2 (nativeMaskedMeasure A T AC o X kappa l p b v) where
  toFun u := (nativeMaskedPullback_memLp A T AC o X kappa l p hp b v u).toLp
    (u ∘ closedPieceAmbientMap l.group F (p v))
  map_add' u w := by
    apply Lp.ext
    filter_upwards [(nativeMaskedPullback_memLp A T AC o X kappa l p hp b v (u+w)).coeFn_toLp,
      (nativeMaskedPullback_memLp A T AC o X kappa l p hp b v u).coeFn_toLp,
      (nativeMaskedPullback_memLp A T AC o X kappa l p hp b v w).coeFn_toLp,
      Lp.coeFn_add
        ((nativeMaskedPullback_memLp A T AC o X kappa l p hp b v u).toLp _)
        ((nativeMaskedPullback_memLp A T AC o X kappa l p hp b v w).toLp _),
      (nativeMaskedPullback_quasiMeasurePreserving A T AC o X kappa l p hp b v).ae
        (Lp.coeFn_add u w)] with x h1 h2 h3 h4 h5
    exact h1.trans (h5.trans (h4.trans (congrArg₂ (·+·) h2 h3)).symm)
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(nativeMaskedPullback_memLp A T AC o X kappa l p hp b v (c • u)).coeFn_toLp,
      (nativeMaskedPullback_memLp A T AC o X kappa l p hp b v u).coeFn_toLp,
      Lp.coeFn_smul c ((nativeMaskedPullback_memLp A T AC o X kappa l p hp b v u).toLp _),
      (nativeMaskedPullback_quasiMeasurePreserving A T AC o X kappa l p hp b v).ae
        (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
    exact h1.trans (h4.trans (h3.trans (congrArg (c • ·) h2)).symm)

theorem nativeMaskedRestriction_ae (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ) (v : Fin (T.cut o).components)
    (u : Lp ℂ 2 (OrbitSurface.area l.group)) :
    nativeMaskedRestriction A T AC o X kappa l p hp b v u=ᵐ[
      nativeMaskedMeasure A T AC o X kappa l p b v]
        u ∘ closedPieceAmbientMap l.group F (p v) :=
  (nativeMaskedPullback_memLp A T AC o X kappa l p hp b v u).coeFn_toLp

/-- Actual source core means, directly on the SAME full ambient area L2. -/
def ambientCoreMeanMap (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ) :
    Lp ℂ 2 (OrbitSurface.area l.group) →ₗ[ℂ] (Fin (T.cut o).components → ℂ) :=
  (nativeMeanMap A T AC o X kappa l p hp b).comp
    (LinearMap.pi fun v=>nativeMaskedRestriction A T AC o X kappa l p hp b v)

theorem ambientCoreMeanMap_apply (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ) (v : Fin (T.cut o).components)
    (u : Lp ℂ 2 (OrbitSurface.area l.group)) :
    ambientCoreMeanMap A T AC o X kappa l p hp b u v=
      ⨍ x,u (closedPieceAmbientMap l.group F (p v) x)
        ∂nativeMaskedMeasure A T AC o X kappa l p b v := by
  change (⨍ x,nativeMaskedRestriction A T AC o X kappa l p hp b v u x
    ∂nativeMaskedMeasure A T AC o X kappa l p b v)=_
  exact average_congr (nativeMaskedRestriction_ae A T AC o X kappa l p hp b v u)

/-- The original retained-star J is now a genuine complex-linear map
from the SAME actual ambient L2, with no spectral properties postulated. -/
def ambientRetainedMeanMap (p : Fin (T.cut o).components → ℍ)
    (hp : ∀c,p c∈cutOpen l.group F) (b : ℝ)
    (root : Fin (T.cut o).components) (retained : Finset (Fin k))
    (side : Fin k → Finset (Fin (T.cut o).components)) :
    Lp ℂ 2 (OrbitSurface.area l.group) →ₗ[ℂ] (Option {e : Fin k // e∈retained} → ℂ) :=
  (rootLeafLinearMap root (fun e : {e : Fin k // e∈retained}=>
    PlanarCut.childEnd (T.cut o) side e.val)).comp (ambientCoreMeanMap A T AC o X kappa l p hp b)

end WP.V5.Stage1.ActualCoreMean
