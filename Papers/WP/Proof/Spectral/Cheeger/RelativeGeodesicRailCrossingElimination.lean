import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicPeriodicPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRailCrossingCoordinates
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualRailChambers
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicReturnJordanCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiReturnCap
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualInnermostRailReturn
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedPlanarReturn
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedCutReturn
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.Normed.Module.Connected
import Math.Analysis.SmoothPolygonArcFamily
import Math.Analysis.RelativeSmoothPolygonArc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularArcMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicInnerChartSupport
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRoundedArc
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiRailEscape
import Mathlib.Algebra.Order.ToIntervalMod
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicJointMotion
import Math.Geometry.HyperbolicModel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Homotopy.Lifting
import Papers.WP.Proof.External.ArbitraryQuotientNullJordanDisk
import Papers.WP.Proof.External.ShortLoopStraighteningGeometry
import Papers.WP.Proof.Geometry.ActualFermiCollar.ActualFermiCoordinates
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity
import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Geometry.HyperbolicQuotientSurface
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic
import Papers.WP.Proof.Local.CutTree.Classical
import Papers.WP.Proof.Local.CutTree.WallGerms
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiCylinder
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicTerminalPlacement
import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses
import Papers.WP.Proof.Topology.PlanarFirstExit
import Papers.WP.Proof.Topology.PlanarHorizontalCrosscut
import Vendor.PlanarJordan.Schoenflies.CrosscutCells
import Vendor.PlanarJordan.Schoenflies.Square
import Vendor.PlanarJordan.Schoenflies.Subarc
import Mathlib.Analysis.Normed.Group.Bounded
import Papers.WP.Proof.Topology.PlanarPolygonRailPlacement
import Math.Analysis.AnchoredSecantArc
import Papers.WP.Proof.Topology.PlanarRegularRailReturn
import Math.Analysis.StablePolygonVertexMotion
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Basic.Real.Basic
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicRegularFermiReturnMotion
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.DiscreteSubset
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicFermiPlacement
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualCuspMotion
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualFermiRadialMotion

noncomputable section ActualCleanCapPeriodicCrossingRemoval

/-! A transverse innermost cap on the literal original Fermi rail
now feeds the actual smooth compact crossing-removal motion. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000

open Filter Function Metric Set Schoenflies
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

local notation "π" => OrbitSurface.projection Γ

/-- The literal rail segment of an original Fermi cap becomes the
actual fixed-radius straight segment in the secant chart. -/
private theorem clean_fermi_rail_segment
    (frame : SL(2, ℝ)) (r a b : ℝ) (hab : a≤b) :
    let e := originalFermiSecantChart frame
    let rail (s : ℝ) := frame • fermiPoint r s
    segment ℝ (e (rail a)) (e (rail b)) ⊆ e '' (rail '' Icc a b) := by
  let e := originalFermiSecantChart frame
  let rail (s : ℝ) := frame • fermiPoint r s
  change segment ℝ (e (rail a)) (e (rail b)) ⊆ e '' (rail '' Icc a b)
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩
  let s := AffineMap.lineMap a b t
  have hs : s ∈ Icc a b := (convex_Icc (𝕜 := ℝ) a b).segment_subset
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (lineMap_mem_segment ℝ a b ht)
  refine ⟨rail s,⟨s,hs,rfl⟩,?_⟩
  change e (rail s)=AffineMap.lineMap (e (rail a)) (e (rail b)) t
  rw [originalFermiSecantChart_point,originalFermiSecantChart_point,originalFermiSecantChart_point]
  apply Complex.ext
  · dsimp only [s]
    simp [AffineMap.lineMap_apply_module,Complex.add_re,Complex.real_smul]
  · simp [AffineMap.lineMap_apply_module,Complex.add_im,Complex.real_smul]
    ring

/-- The literal meridian segment of an original Fermi cap becomes the
actual fixed-angle straight segment in the secant chart. -/
private theorem clean_fermi_meridian_segment
    (frame : SL(2, ℝ)) (r a b : ℝ) (hab : a≤b) :
    let e := originalFermiSecantChart frame
    let rail (s : ℝ) := frame • fermiPoint s r
    segment ℝ (e (rail a)) (e (rail b)) ⊆ e '' (rail '' Icc a b) := by
  let e := originalFermiSecantChart frame
  let rail (s : ℝ) := frame • fermiPoint s r
  change segment ℝ (e (rail a)) (e (rail b)) ⊆ e '' (rail '' Icc a b)
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t,ht,rfl⟩
  let s := AffineMap.lineMap a b t
  have hs : s ∈ Icc a b := (convex_Icc (𝕜 := ℝ) a b).segment_subset
    (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) (lineMap_mem_segment ℝ a b ht)
  refine ⟨rail s,⟨s,hs,rfl⟩,?_⟩
  change e (rail s)=AffineMap.lineMap (e (rail a)) (e (rail b)) t
  rw [originalFermiSecantChart_point,originalFermiSecantChart_point,originalFermiSecantChart_point]
  apply Complex.ext
  · simp [AffineMap.lineMap_apply_module, Complex.add_re, Complex.real_smul]
    ring
  · simp [s, AffineMap.lineMap_apply_module, Complex.add_im, Complex.real_smul]

/-- Remove the two transverse contacts of a clean linear cap in a smooth chart. -/
theorem exists_actual_periodic_crossing_removal_of_clean_linear_cap_in_chart
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0)
    (hProj : ∀ t : unitInterval, π (q t.val)=f.map t)
    (hProjSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1))
    (g : Γ) (hDeck : ∀ t, q (t+1)=g • q t)
    (e : ℍ ≃ₜ ℂ) (hInv : ContDiff ℝ ∞ (fun x : ℂ => (e.symm x : ℂ)))
    (hFwd : ∀ z : ℍ, ContDiffAt ℝ ∞ (fun w : ℂ => e (UpperHalfPlane.ofComplex w)) (z : ℂ))
    (hCurve : ∀ p : ℝ → ℍ, ContDiff ℝ ∞ (fun x => (p x : ℂ)) → ContDiff ℝ ∞ (e ∘ p))
    (rail : ℝ → ℍ) (normal : ℂ →L[ℝ] ℝ) (hNormal : Surjective normal)
    {r u v : ℝ} (huv : u < v) (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω)) :
    let K := k '' closedBall (0 : ℂ) 1
    let E := (π ∘ q) ⁻¹' range (π ∘ rail)
    (∀ s, normal (e (rail s)) = r) →
    (segment ℝ (e (rail u)) (e (rail v)) ⊆ e '' (rail '' Icc u v)) →
    (∀ z ∈ Ω, π z ∈ range (π ∘ rail) → normal (e z) = r) →
    ∀ R : OriginalFermiRailReturn Γ q rail u v,
      K ⊆ Ω →
      frontier K = (fun t : ℝ => R.deck • q t) '' Icc R.start R.finish ∪ rail '' Icc u v →
      Disjoint (π '' interior K) f.trace →
      Disjoint (Ioo u v) ((π ∘ rail) ⁻¹' f.trace) →
      (∀ t ∈ Ioo R.start R.finish, normal (e (R.deck • q t)) ≠ r) →
      deriv (fun t => normal (e (R.deck • q t))) R.start≠0 →
      deriv (fun t => normal (e (R.deck • q t))) R.finish≠0 →
      (Ico (0 : ℝ) 1 ∩ E).Finite →
      ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
        (∀ x, p x=M.coverLift (1,q x)) ∧ (∀ x, p (x+1)=g • p x) ∧
        ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
        InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
        (∀ (t : unitInterval) z, z∈fixed → M.coverLift (t,z)=z) ∧
        (∀ x, π (p x) ∈ range (π ∘ rail) → p =ᶠ[𝓝 x] q) ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).ncard+2 =
          (Ico (0 : ℝ) 1 ∩ E).ncard := by
  let K := k '' closedBall (0 : ℂ) 1
  dsimp only
  intro hFeet hChordLine hSeam R hK hFront hCapInt hOffRail hNo hDu hDv hOldFin
  let q' (x : ℝ) := R.deck • q x
  let g' := R.deck*g*R.deck⁻¹
  let E := (π ∘ q) ⁻¹' range (π ∘ rail)
  have hQ' : π ∘ q' = π ∘ q := funext fun t => OrbitSurface.projection_smul Γ R.deck (q t)
  have hDeck' (x : ℝ) : q' (x+1)=g' • q' x := by
    dsimp only [q',g']
    rw [hDeck]
    simp only [mul_smul,inv_smul_smul]
  have hKCompact : IsCompact K := (isCompact_closedBall _ _).image k.continuous
  have hQIn : q' '' Icc R.start R.finish ⊆ K := by
    intro y hy
    have h : y∈frontier K := hFront.symm ▸ Or.inl hy
    exact hKCompact.isClosed.closure_eq ▸ h.1
  obtain ⟨hq',hReg'⟩ := contDiff_regular_actual_mobius_lift (R.deck : SL(2,ℝ)) q hq hReg
  let F := e ∘ q'
  have hF : ContDiff ℝ ∞ F := hCurve q' hq'
  have hEnds : normal (F R.start) = r ∧ normal (F R.finish) = r := by
    change normal (e (q' R.start)) = r ∧ normal (e (q' R.finish)) = r
    rcases R.feet with h | h
    · rw [show q' R.start = rail u from h.1, show q' R.finish = rail v from h.2, hFeet, hFeet]
      exact ⟨rfl, rfl⟩
    · rw [show q' R.start = rail v from h.1, show q' R.finish = rail u from h.2, hFeet, hFeet]
      exact ⟨rfl, rfl⟩
  let rotated (t : ℝ) := (normal (F t) : ℂ) * Complex.I
  have hRot : ContDiff ℝ 1 rotated :=
    ((Complex.ofRealCLM.contDiff.comp (normal.contDiff.comp hF)).mul contDiff_const).of_le (by simp)
  have hIm (t : ℝ) : (rotated t).im = normal (F t) := by
    simp [rotated, Complex.mul_im]
  obtain ⟨σ, ε, hσ, hε, _, hAbove, hBelow⟩ := exists_signed_regular_fermi_return_margins
    rotated hRot R.ordered (by simpa only [hIm] using hEnds.1) (by simpa only [hIm] using hEnds.2)
    (by simpa only [hIm, F, Function.comp_apply, q'] using hDu)
    (by simpa only [hIm, F, Function.comp_apply, q'] using hDv)
    (fun t ht => by simpa only [hIm, F, Function.comp_apply, q'] using hNo t ht)
  let V := Ω
  have hV : IsOpen V := hΩ
  have hKV : K ⊆ V := hK
  have hVΩ : V ⊆ Ω := Subset.rfl
  have hPer' : Periodic (π ∘ q') 1 := by
    intro x
    change π (q' (x+1))=π (q' x)
    rw [hDeck']
    exact OrbitSurface.projection_smul Γ g' (q' x)
  let coord := e.trans complexToPolygonPlane.toHomeomorph
  obtain ⟨A,a,l,c,d,w,b,B,W,D,hBudgetA,hBudgetB,hAa,hal,hlc,hcU,hVd,hdw,hwb,hbB,hShort,
    hW,hD,hKD,hDW,hWV,hQV,hQW,hQD,hRemoteD,hRemote,hExterior,hUnbound⟩ :=
    exists_separated_clean_cap_sheets_and_original_time_windows π (OrbitSurface.continuous_projection Γ)
      q' (UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr hq'.continuous)
      hPer' k coord K V hV rfl hKV R.ordered R.short hε hQIn
      (fun A B hA hB _ => by
        rw [hQ']
        exact actual_clean_return_cap_disjoint_projected_outer_of_margins
          f hf q hProj g hDeck rail huv R K hFront hCapInt hOffRail A B hA hB)
  let L : ℂ →L[ℝ] ℝ := σ • normal
  let θ := σ * r
  have hL : Surjective L := by
    intro x
    obtain ⟨w, hw⟩ := hNormal (σ⁻¹ * x)
    refine ⟨w, ?_⟩
    change σ * normal w = x
    rw [hw, ← mul_assoc, mul_inv_cancel₀ hσ, one_mul]
  have hLevel (z : ℍ) (hz : z ∈ V) (he : π z ∈ range (π ∘ rail)) : L (e z) = θ := by
    change σ * normal (e z) = σ * r
    rw [hSeam z hz he]
  have hAbove' (x : ℝ) (hx : x ∈ Ioo R.start R.finish) : θ < L (F x) := by
    have he := hAbove x hx
    change σ * r < σ * (rotated x).im at he
    rw [hIm] at he
    exact he
  have hSimple' : InjOn q' (Icc A B) := by
    intro x hx y hy he
    have hPr : π (q x)=π (q y) := by
      change (π ∘ q) x=(π ∘ q) y
      rw [←hQ']
      exact congrArg π he
    obtain ⟨n,hn⟩ := exists_integer_shift_of_original_simple_projection_eq f hf q hProj g hDeck hPr
    have hp : (n : ℝ)<1 := by linarith [hx.1,hx.2,hy.1,hy.2]
    have hm : (-1 : ℝ)<n := by linarith [hx.1,hx.2,hy.1,hy.2]
    have hnp : n<(1 : ℤ) := by exact_mod_cast hp
    have hnm : (-1 : ℤ)<n := by exact_mod_cast hm
    have hz : n=0 := by omega
    simpa only [hz,Int.cast_zero,add_zero] using hn.symm
  have hProjSimple' : InjOn (π ∘ q') (Ico (0 : ℝ) 1) := by rwa [hQ']
  have huHit : π (q' R.start)∈range (π ∘ rail) := by
    rcases R.feet with h|h
    · exact ⟨u,(congrArg π h.1).symm⟩
    · exact ⟨v,(congrArg π h.1).symm⟩
  have hvHit : π (q' R.finish)∈range (π ∘ rail) := by
    rcases R.feet with h|h
    · exact ⟨v,(congrArg π h.2).symm⟩
    · exact ⟨u,(congrArg π h.2).symm⟩
  have hBelow' (x : ℝ) (hx : x∈Icc A B) (hOut : x∉Icc R.start R.finish) : L (F x)<θ :=
    by
      have he := hBelow x ⟨hBudgetA.trans_le hx.1, hx.2.trans_lt hBudgetB⟩ hOut
      change σ * (rotated x).im < σ * r at he
      rw [hIm] at he
      exact he
  have hRailIn : rail '' Icc u v ⊆ D := by
    intro z hz
    have hz' : z∈frontier K := hFront.symm ▸ Or.inr hz
    exact hKD (hKCompact.isClosed.closure_eq ▸ hz'.1)
  have hChord : segment ℝ (F R.finish) (F R.start) ⊆ e '' D := by
    have hs := hChordLine.trans (image_mono hRailIn)
    rcases R.feet with h|h
    · change segment ℝ (e (q' R.finish)) (e (q' R.start)) ⊆ e '' D
      rw [show q' R.finish=rail v from h.2,show q' R.start=rail u from h.1,segment_symm]
      exact hs
    · change segment ℝ (e (q' R.finish)) (e (q' R.start)) ⊆ e '' D
      rw [show q' R.finish=rail u from h.2,show q' R.start=rail v from h.1]
      exact hs
  have hCoord : coord '' D = complexToPolygonPlane '' (e '' D) := by
    change (complexToPolygonPlane ∘ e) '' D = _
    rw [image_comp]
  have hFixW : Disjoint (π '' fixed) (π '' W) := hFixed.mono_right (image_mono (hWV.trans hVΩ))
  have hFin' : (Ico (0 : ℝ) 1 ∩ (π ∘ q') ⁻¹' range (π ∘ rail)).Finite := by rwa [hQ']
  obtain ⟨M,p',hP',_,_,_,_,hCleared,hOuter,hHold,hFin,hCount⟩ :=
    exists_actual_periodic_regular_return_motion_of_separated_cap_in_chart
      e hInv hFwd q' g' hDeck' hq' hReg' hF (range (π ∘ rail)) L hL θ
      hAa hal hlc hcU R.ordered hVd hdw hwb hbB hShort hSimple' hProjSimple'
      V W D hV hW hD (subset_closure.trans hDW) hWV (hInj.mono hVΩ)
      ((image_mono hVΩ).trans hInside) hQV hQW hQD hRemoteD fixed hFixW
      hLevel hRemote hFin' huHit hvHit hAbove' hBelow' hChord
      (by rwa [←hCoord]) (by rwa [←hCoord])
  let p (x : ℝ) := M.coverLift (1,q x)
  have hPdeck (x : ℝ) : p (x+1)=g • p x := by
    dsimp only [p]
    rw [hDeck,M.coverLift_smul]
  have hPTrans (x : ℝ) : p' x=R.deck • p x := by
    rw [hP' x]
    exact M.coverLift_smul 1 R.deck (q x)
  have hPProj : π ∘ p' = π ∘ p := by
    funext x
    change π (p' x)=π (p x)
    rw [hPTrans]
    exact OrbitSurface.projection_smul Γ R.deck (p x)
  have hClear (x : ℝ) (hx : x∈Icc A B) : π (p x)∉range (π ∘ rail) := by
    change (π ∘ p) x∉range (π ∘ rail)
    rw [←hPProj]
    exact hCleared x hx
  have hQSame (x : ℝ) (hx : x∈Icc B (A+1)) : p x=q x := by
    apply MulAction.injective R.deck
    change R.deck • p x = R.deck • q x
    exact (hPTrans x).symm.trans (hOuter x hx)
  obtain ⟨hPC,hPR,hPS⟩ := M.regular_endpoint_coverLift q hq hReg
  refine ⟨M,p,fun _ => rfl,hPdeck,hPC,hPR,hPS _ hProjSimple,hHold,?_,?_,?_⟩
  · intro x hx
    exact eventuallyEq_of_surviving_periodic_rail_crossing p q g hPdeck hDeck
      (range (π ∘ rail)) hClear (fun x hx => hQSame x hx) x hx
  · rwa [← hPProj]
  · rw [← hPProj, ← hQ']
    exact hCount

private theorem exists_actual_periodic_crossing_removal_of_clean_linear_cap
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0)
    (hProj : ∀ t : unitInterval, π (q t.val)=f.map t)
    (hProjSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1))
    (g : Γ) (hDeck : ∀ t, q (t+1)=g • q t)
    (frame : SL(2, ℝ)) (rail : ℝ → ℍ) (normal : ℂ →L[ℝ] ℝ) (hNormal : Surjective normal)
    {r u v : ℝ} (huv : u < v) (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω)) :
    let e := originalFermiSecantChart frame
    let K := k '' closedBall (0 : ℂ) 1
    let E := (π ∘ q) ⁻¹' range (π ∘ rail)
    (∀ s, normal (e (rail s)) = r) →
    (segment ℝ (e (rail u)) (e (rail v)) ⊆ e '' (rail '' Icc u v)) →
    (∀ z ∈ Ω, π z ∈ range (π ∘ rail) → normal (e z) = r) →
    ∀ R : OriginalFermiRailReturn Γ q rail u v,
      K ⊆ Ω →
      frontier K = (fun t : ℝ => R.deck • q t) '' Icc R.start R.finish ∪ rail '' Icc u v →
      Disjoint (π '' interior K) f.trace →
      Disjoint (Ioo u v) ((π ∘ rail) ⁻¹' f.trace) →
      (∀ t ∈ Ioo R.start R.finish, normal (e (R.deck • q t)) ≠ r) →
      deriv (fun t => normal (e (R.deck • q t))) R.start≠0 →
      deriv (fun t => normal (e (R.deck • q t))) R.finish≠0 →
      (Ico (0 : ℝ) 1 ∩ E).Finite →
      ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
        (∀ x, p x=M.coverLift (1,q x)) ∧ (∀ x, p (x+1)=g • p x) ∧
        ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
        InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
        (∀ (t : unitInterval) z, z∈fixed → M.coverLift (t,z)=z) ∧
        (∀ x, π (p x) ∈ range (π ∘ rail) → p =ᶠ[𝓝 x] q) ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).ncard+2 =
          (Ico (0 : ℝ) 1 ∩ E).ncard :=
  exists_actual_periodic_crossing_removal_of_clean_linear_cap_in_chart f hf q hq hReg hProj
    hProjSimple g hDeck (originalFermiSecantChart frame) (originalFermiSecantChart_contDiff_inverse frame)
    (originalFermiSecantChart_contDiffAt_upper frame)
    (originalFermiSecantChart_contDiff_curve frame) rail normal hNormal
    huv k Ω hΩ hInj hInside fixed hFixed



/-- Remove the two crossings of a genuine charted innermost Fermi
return. Normalization chooses both exterior collars and the moving
sheet, and the untouched original lift keeps its original deck. -/
theorem exists_actual_periodic_crossing_removal_of_clean_fermi_cap
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0)
    (hProj : ∀ t : unitInterval, π (q t.val)=f.map t)
    (hProjSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1))
    (g : Γ) (hDeck : ∀ t, q (t+1)=g • q t)
    (target : ClosedLoop (OrbitSurface Γ)) (hTarget : target.Simple)
    (lift : C(unitInterval,ℍ)) (hLift : ∀ t, π (lift t)=target.map t)
    (γ : Γ) (hEnd : lift 1=(γ : SL(2,ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|)
    {r u v : ℝ} (huv : u<v)
    (hr : |r|<Real.arsinh (1/Real.sinh (translationLength (γ : SL(2,ℝ))/2)))
    (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω)) :
    let frame := conjugator γ hγ
    let e := originalFermiSecantChart frame
    let rail (s : ℝ) := frame • fermiPoint r s
    let K := k '' closedBall (0 : ℂ) 1
    let E := (π ∘ q) ⁻¹' range (π ∘ rail)
    ∀ R : OriginalFermiRailReturn Γ q rail u v,
      K ⊆ Ω →
      frontier K = (fun t : ℝ => R.deck • q t) '' Icc R.start R.finish ∪ rail '' Icc u v →
      Disjoint (π '' interior K) f.trace →
      Disjoint (Ioo u v) ((π ∘ rail) ⁻¹' f.trace) →
      deriv (fun t => (e (R.deck • q t)).im) R.start≠0 →
      deriv (fun t => (e (R.deck • q t)).im) R.finish≠0 →
      (Ico (0 : ℝ) 1 ∩ E).Finite →
      ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
        (∀ x, p x=M.coverLift (1,q x)) ∧ (∀ x, p (x+1)=g • p x) ∧
        ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
        InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
        (∀ (t : unitInterval) z, z∈fixed → M.coverLift (t,z)=z) ∧
        (∀ x, π (p x) ∈ range (π ∘ rail) → p =ᶠ[𝓝 x] q) ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).ncard+2 =
          (Ico (0 : ℝ) 1 ∩ E).ncard := by
  let frame := conjugator γ hγ
  let e := originalFermiSecantChart frame
  let rail (s : ℝ) := frame • fermiPoint r s
  let K := k '' closedBall (0 : ℂ) 1
  dsimp only
  intro R hK hFront hCapInt hOffRail hDu hDv hOldFin
  have hKCompact : IsCompact K := (isCompact_closedBall _ _).image k.continuous
  obtain ⟨V, hV, hKV, hVΩ, hRailV⟩ := exists_actual_single_fermi_rail_sheet target hTarget lift hLift
    γ hEnd hγ q hr R.deck R.start R.finish K Ω hKCompact hK hΩ R.feet R.noInterveningHit hFront
  have hSurj : Surjective Complex.imCLM := fun x => ⟨⟨0, x⟩, rfl⟩
  have hFeet (s : ℝ) : e (rail s) = (⟨s, r⟩ : ℂ) := originalFermiSecantChart_point frame r s
  have hFiber (z : ℍ) (hz : (e z).im = r) : ∃ s, z = rail s := by
    refine ⟨(e z).re, e.injective ?_⟩
    rw [hFeet]
    exact Complex.ext rfl hz
  have hNo (t : ℝ) (ht : t ∈ Ioo R.start R.finish) : (e (R.deck • q t)).im ≠ r := by
    intro h
    obtain ⟨x, hx⟩ := hFiber (R.deck • q t) h
    exact R.noInterveningHit t ht ⟨x, (congrArg π hx).symm⟩
  exact exists_actual_periodic_crossing_removal_of_clean_linear_cap f hf q hq hReg hProj hProjSimple
    g hDeck frame rail Complex.imCLM hSurj (r := r) huv k V hV (hInj.mono hVΩ)
    ((image_mono hVΩ).trans hInside) fixed (hFixed.mono_right (image_mono hVΩ))
    (fun s => congrArg Complex.im (hFeet s)) (clean_fermi_rail_segment frame r u v huv.le)
    hRailV R hKV hFront hCapInt hOffRail hNo hDu hDv hOldFin

/-- A clean return to a bounded physical Fermi meridian admits a smooth
crossing removal. The original deck and protected trajectories are preserved
and the full-period count at that meridian drops by two. -/
theorem exists_actual_periodic_meridian_removal_of_clean_cap
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0)
    (hProj : ∀ t : unitInterval, π (q t.val)=f.map t)
    (hProjSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1))
    (g : Γ) (hDeck : ∀ t, q (t+1)=g • q t)
    (frame : SL(2, ℝ)) {r low u v high : ℝ}
    (hLow : low ≤ u) (huv : u < v) (hHigh : v ≤ high)
    (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω)) :
    let e := originalFermiSecantChart frame
    let rail (s : ℝ) := frame • fermiPoint (max low (min high s)) r
    let K := k '' closedBall (0 : ℂ) 1
    let E := (π ∘ q) ⁻¹' range (π ∘ rail)
    (∀ z ∈ Ω, π z ∈ range (π ∘ rail) → (e z).re = r) →
    ∀ R : OriginalFermiRailReturn Γ q rail u v,
      K ⊆ Ω →
      frontier K = (fun t : ℝ => R.deck • q t) '' Icc R.start R.finish ∪ rail '' Icc u v →
      Disjoint (π '' interior K) f.trace →
      Disjoint (Ioo u v) ((π ∘ rail) ⁻¹' f.trace) →
      (∀ t ∈ Ioo R.start R.finish, (e (R.deck • q t)).re ≠ r) →
      deriv (fun t => (e (R.deck • q t)).re) R.start≠0 →
      deriv (fun t => (e (R.deck • q t)).re) R.finish≠0 →
      (Ico (0 : ℝ) 1 ∩ E).Finite →
      ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
        (∀ x, p x=M.coverLift (1,q x)) ∧ (∀ x, p (x+1)=g • p x) ∧
        ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
        InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
        (∀ (t : unitInterval) z, z∈fixed → M.coverLift (t,z)=z) ∧
        (∀ x, π (p x) ∈ range (π ∘ rail) → p =ᶠ[𝓝 x] q) ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).ncard+2 =
          (Ico (0 : ℝ) 1 ∩ E).ncard := by
  let e := originalFermiSecantChart frame
  let rail (s : ℝ) := frame • fermiPoint (max low (min high s)) r
  dsimp only
  intro hSeam R hK hFront hCapInt hOffRail hNo hDu hDv hOldFin
  have hSurj : Surjective Complex.reCLM := fun x => ⟨⟨x, 0⟩, rfl⟩
  let fullLine (s : ℝ) := frame • fermiPoint s r
  have hFeet (s : ℝ) : (e (rail s)).re = r :=
    congrArg Complex.re (originalFermiSecantChart_point frame (max low (min high s)) r)
  have hClip (s : ℝ) (hs : s ∈ Icc u v) : rail s = fullLine s := by
    dsimp only [rail, fullLine]
    rw [min_eq_right (hs.2.trans hHigh), max_eq_right (hLow.trans hs.1)]
  have hImage : rail '' Icc u v = fullLine '' Icc u v := image_congr hClip
  have hSeg : segment ℝ (e (rail u)) (e (rail v)) ⊆ e '' (rail '' Icc u v) := by
    rw [hClip u ⟨le_rfl, huv.le⟩, hClip v ⟨huv.le, le_rfl⟩, hImage]
    exact clean_fermi_meridian_segment frame r u v huv.le
  exact exists_actual_periodic_crossing_removal_of_clean_linear_cap f hf q hq hReg hProj hProjSimple
    g hDeck frame rail Complex.reCLM hSurj (r := r) huv k Ω hΩ hInj hInside fixed hFixed
    hFeet hSeg
    hSeam R hK hFront hCapInt hOffRail hNo hDu hDv hOldFin

/-- A clean return to a bounded longitudinal Fermi rail admits the same
actual periodic smooth crossing removal. At zero radius this is the
bounded vertical meridian of a parabolic frame. -/
theorem exists_actual_periodic_crossing_removal_of_clean_bounded_fermi_cap
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0)
    (hProj : ∀ t : unitInterval, π (q t.val)=f.map t)
    (hProjSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1))
    (g : Γ) (hDeck : ∀ t, q (t+1)=g • q t)
    (frame : SL(2, ℝ)) {r low u v high : ℝ}
    (hLow : low ≤ u) (huv : u < v) (hHigh : v ≤ high)
    (k : ℂ ≃ₜ ℍ) (Ω : Set ℍ) (hΩ : IsOpen Ω) (hInj : InjOn π Ω)
    (hInside : π '' Ω ⊆ interior (imageDomain Γ C))
    (fixed : Set ℍ) (hFixed : Disjoint (π '' fixed) (π '' Ω)) :
    let e := originalFermiSecantChart frame
    let rail (s : ℝ) := frame • fermiPoint r (max low (min high s))
    let K := k '' closedBall (0 : ℂ) 1
    let E := (π ∘ q) ⁻¹' range (π ∘ rail)
    (∀ z ∈ Ω, π z ∈ range (π ∘ rail) → (e z).im = r) →
    ∀ R : OriginalFermiRailReturn Γ q rail u v,
      K ⊆ Ω →
      frontier K = (fun t : ℝ => R.deck • q t) '' Icc R.start R.finish ∪ rail '' Icc u v →
      Disjoint (π '' interior K) f.trace →
      Disjoint (Ioo u v) ((π ∘ rail) ⁻¹' f.trace) →
      (∀ t ∈ Ioo R.start R.finish, (e (R.deck • q t)).im ≠ r) →
      deriv (fun t => (e (R.deck • q t)).im) R.start≠0 →
      deriv (fun t => (e (R.deck • q t)).im) R.finish≠0 →
      (Ico (0 : ℝ) 1 ∩ E).Finite →
      ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
        (∀ x, p x=M.coverLift (1,q x)) ∧ (∀ x, p (x+1)=g • p x) ∧
        ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
        InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
        (∀ (t : unitInterval) z, z∈fixed → M.coverLift (t,z)=z) ∧
        (∀ x, π (p x) ∈ range (π ∘ rail) → p =ᶠ[𝓝 x] q) ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).Finite ∧
        (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).ncard+2 =
          (Ico (0 : ℝ) 1 ∩ E).ncard := by
  let e := originalFermiSecantChart frame
  let rail (s : ℝ) := frame • fermiPoint r (max low (min high s))
  dsimp only
  intro hSeam R hK hFront hCapInt hOffRail hNo hDu hDv hOldFin
  have hSurj : Surjective Complex.imCLM := fun x => ⟨⟨0, x⟩, rfl⟩
  let fullLine (s : ℝ) := frame • fermiPoint r s
  have hFeet (s : ℝ) : (e (rail s)).im = r :=
    congrArg Complex.im (originalFermiSecantChart_point frame r (max low (min high s)))
  have hClip (s : ℝ) (hs : s ∈ Icc u v) : rail s = fullLine s := by
    dsimp only [rail, fullLine]
    rw [min_eq_right (hs.2.trans hHigh), max_eq_right (hLow.trans hs.1)]
  have hImage : rail '' Icc u v = fullLine '' Icc u v := image_congr hClip
  have hSeg : segment ℝ (e (rail u)) (e (rail v)) ⊆ e '' (rail '' Icc u v) := by
    rw [hClip u ⟨le_rfl, huv.le⟩, hClip v ⟨huv.le, le_rfl⟩, hImage]
    exact clean_fermi_rail_segment frame r u v huv.le
  exact exists_actual_periodic_crossing_removal_of_clean_linear_cap f hf q hq hReg hProj hProjSimple
    g hDeck frame rail Complex.imCLM hSurj (r := r) huv k Ω hΩ hInj hInside fixed hFixed
    hFeet hSeg
    hSeam R hK hFront hCapInt hOffRail hNo hDu hDv hOldFin

end WP.Spectral.RelativeGeodesic

end ActualCleanCapPeriodicCrossingRemoval

noncomputable section ActualCutCrossingTransport

/-! Actual endpoint transport preserves the open cut and the
transversality of each surviving original physical crossing. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

open Filter Function Set
open scoped MatrixGroups Topology UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain WP.V5.Stage1.FermiCollar
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

theorem CompactCutIsotopy.mapsTo_actual_cut_interior (A : CompactCutIsotopy Γ C) (t : ℝ) :
    MapsTo (A.map t) (interior (imageDomain Γ C)) (interior (imageDomain Γ C)) := by
  obtain ⟨K,_,hK,hFix⟩ := A.supported
  intro x hx
  by_contra h
  have hOut : A.map t x∉K := fun h' => h (hK h')
  have he : A.map t (A.map t x)=A.map t x := hFix t _ hOut
  have hxEq : A.map t x=x := (A.map t).injective he
  exact h (hxEq.symm ▸ hx)

/-- Project a literal deck-equivariant original real lift to its
closed orbit-surface loop without changing the base parameter. -/
def closedLoop_of_periodic_lift (q : ℝ → ℍ) (hq : Continuous q) (g : Γ)
    (hDeck : ∀ x, q (x+1)=g • q x) : ClosedLoop (OrbitSurface Γ) where
  map := ⟨fun t => OrbitSurface.projection Γ (q t.val),
    ((OrbitSurface.continuous_projection Γ).comp hq).comp continuous_subtype_val⟩
  closed := by
    change OrbitSurface.projection Γ (q 0)=OrbitSurface.projection Γ (q 1)
    have hOne : q 1=g • q 0 := by simpa only [zero_add] using hDeck 0
    rw [hOne,OrbitSurface.projection_smul]

theorem closedLoop_of_periodic_lift_simple (q : ℝ → ℍ) (hq : Continuous q) (g : Γ)
    (hDeck : ∀ x, q (x+1)=g • q x)
    (hSimple : InjOn (OrbitSurface.projection Γ ∘ q) (Ico (0 : ℝ) 1)) :
    (closedLoop_of_periodic_lift q hq g hDeck).Simple := by
  intro s hs t ht he
  apply Subtype.ext
  exact hSimple ⟨hs.1,hs.2⟩ ⟨ht.1,ht.2⟩ he

/-- An actual surviving projected rail intersection retains the
derivative of every original lifted transverse coordinate. -/
theorem transverse_actual_fermi_crossings_of_unchanged_lift_germs
    (frame : SL(2,ℝ)) (r : ℝ) (p q : ℝ → ℍ)
    (hOriginal : ∀ (δ : Γ) t, (fermiFrameChart frame (δ • q t)).1=r →
      deriv (fun x => (fermiFrameChart frame (δ • q x)).1) t≠0)
    (hGerm : ∀ t, OrbitSurface.projection Γ (p t) ∈
      range (fun s : ℝ => OrbitSurface.projection Γ (frame • fermiPoint r s)) → p =ᶠ[𝓝 t] q) :
    ∀ (δ : Γ) t, (fermiFrameChart frame (δ • p t)).1=r →
      deriv (fun x => (fermiFrameChart frame (δ • p x)).1) t≠0 := by
  intro δ t h
  have hCoord := fermiFrameChart_point_apply frame (δ • p t)
  rw [h] at hCoord
  have hHit : OrbitSurface.projection Γ (p t) ∈
      range (fun s : ℝ => OrbitSurface.projection Γ (frame • fermiPoint r s)) :=
    ⟨_,(congrArg (OrbitSurface.projection Γ) hCoord).trans (OrbitSurface.projection_smul Γ δ (p t))⟩
  have hEq := hGerm t hHit
  have hRad : (fun x => (fermiFrameChart frame (δ • p x)).1) =ᶠ[𝓝 t]
      (fun x => (fermiFrameChart frame (δ • q x)).1) := by
    filter_upwards [hEq] with s hs
    exact congrArg (fun z : ℍ => (fermiFrameChart frame (δ • z)).1) hs
  rw [hRad.deriv_eq]
  exact hOriginal δ t (hRad.eq_of_nhds ▸ h)


end WP.Spectral.RelativeGeodesic

end ActualCutCrossingTransport

noncomputable section ActualOrderedFermiCrossingRemoval

/-! One original chronological transverse crossing list gives a real
decrease on its own finite cut while already placed curves stay fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000

open Filter Function Metric Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.External.HyperbolicPacking WP.Topology.SimpleLoopPrimitive
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortFillingGeometry

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z∈cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- On the actual cut of the given source, the current chronological
nonempty crossing list supplies its own clean returning cap and
strictly removes two of its crossings. All the protected original
components are pointwise fixed throughout the whole lifted motion. -/
theorem exists_actual_cut_crossing_removal_of_ordered_fermi_crossings {ι : Type*} [Finite ι]
    (P : SurfaceGroup) (l : SL2Lift (Deck P)) (hΔ : Δ≤l.group)
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (q : ℝ → ℍ) (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x≠0)
    (hCont : Continuous q) (hProj : ∀ t : unitInterval, π (q t.val)=f.map t)
    (γ : Γ) (hDeck : ∀ t, q (t+1)=γ • q t)
    (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|)
    (H : ℍ ≃ₜ ℍ) (hEquiv : ∀ (δ : Γ) x, H (δ • x)=δ • H x)
    {a b r : ℝ} (hZero : 0∈Ioo a b) (hr : r∈Ioo a b)
    (hrTube : |r|<Real.arsinh (1/Real.sinh (translationLength (γ : SL(2,ℝ))/2)))
    (event : ℤ → ℝ) (hStrict : StrictMono event) {n : ℕ} (hn : 0<n)
    (hPeriod : ∀ i, event (i+(n:ℤ))=event i+1)
    (hOldInterior : f.trace⊆interior (imageDomain Γ C))
    (placed : ι → ClosedLoop (OrbitSurface Γ)) (hNonNull : ∀ i, basedClass (placed i)≠1)
    (hAvoidOld : ∀ i, Disjoint (placed i).trace f.trace) :
    let frame := conjugator γ hγ
    let rail (s : ℝ) := frame • fermiPoint r s
    let radius (δ : Γ) (t : ℝ) := (fermiFrameChart frame (δ • q t)).1
    let E := (π ∘ q) ⁻¹' range (π ∘ rail)
    (∀ R s : ℝ, R∈Icc a b → R+r∈Icc a b →
      H (frame • fermiPoint R s)=frame • fermiPoint (R+r) s) →
    (∀ δ, ContDiff ℝ 1 (radius δ)) →
    (∀ δ t, radius δ t=r → deriv (radius δ) t≠0) →
    (∀ t, π (q t)∈(π ∘ rail) '' Icc 0 (translationLength (γ : SL(2,ℝ))) ↔ t∈range event) →
    (∀ s, π (rail s)∈interior (imageDomain Γ C)) →
    (∀ i, Disjoint (placed i).trace (range (π ∘ rail))) →
    (Ico (0 : ℝ) 1 ∩ E).Finite →
    ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      (∀ x, p x=M.coverLift (1,q x)) ∧ (∀ x, p (x+1)=γ • p x) ∧
      ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧
      (∀ x, π (p x)∈interior (imageDomain Γ C)) ∧
      (∀ i (t : unitInterval) x, π x∈(placed i).trace → M.coverLift (t,x)=x) ∧
      (∀ (δ : Γ) t, (fermiFrameChart frame (δ • p t)).1=r →
        deriv (fun x => (fermiFrameChart frame (δ • p x)).1) t≠0) ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).Finite ∧
      (Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' range (π ∘ rail)).ncard+2=(Ico (0 : ℝ) 1 ∩ E).ncard := by
  let frame := conjugator γ hγ
  let rail (s : ℝ) := frame • fermiPoint r s
  let E := (π ∘ q) ⁻¹' range (π ∘ rail)
  dsimp only
  intro hTranslate hSmooth hTrans hEvents hRailInterior hAvoidRail hFin
  have hTrace : range (π ∘ q)=f.trace := original_lift_projected_trace_eq f q hProj γ hDeck
  have hProjSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1) := by
    intro x hx y hy he
    let u : unitInterval := ⟨x,hx.1,hx.2.le⟩
    let v : unitInterval := ⟨y,hy.1,hy.2.le⟩
    have hU : u∈Ico (0:unitInterval) 1 := ⟨hx.1,hx.2⟩
    have hV : v∈Ico (0:unitInterval) 1 := ⟨hy.1,hy.2⟩
    have he' : f.map u=f.map v := (hProj u).symm.trans (he.trans (hProj v))
    exact congrArg Subtype.val (hf hU hV he')
  have hPhysical : (f.trace ∩ range (π ∘ rail)).Finite := by
    apply (hFin.image (π ∘ q)).subset
    rintro x ⟨⟨t,rfl⟩,ht⟩
    by_cases he : t=1
    · subst t
      have h0 : π (q 0) = f.map 1 := (hProj 0).trans f.closed
      refine ⟨0, ⟨⟨le_rfl, zero_lt_one⟩, ?_⟩, h0⟩
      change π (q 0) ∈ range (π ∘ rail)
      rw [h0]
      exact ht
    have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 (fun h => he (Subtype.ext h))
    refine ⟨t.val, ⟨⟨t.property.1, ht'⟩, ?_⟩, hProj t⟩
    change π (q t.val) ∈ range (π ∘ rail)
    rw [hProj t]
    exact ht
  obtain ⟨u,v,R,k,Ω,huv,hF,hK,hΩ,hInj,_,hInside,hInt,hOff,hProtect⟩ :=
    exists_actual_innermost_fermi_return_of_ordered_crossings Δ F z hz P l hΔ
      f hf q hCont hProj γ hDeck hγ H hEquiv hZero hr hrTube event hStrict hn hPeriod
      hOldInterior placed hNonNull hAvoidOld hTranslate hSmooth hTrans hEvents hRailInterior hAvoidRail hPhysical
  let q₀ : C(unitInterval,ℍ) := ⟨fun t => q t.val,hCont.comp continuous_subtype_val⟩
  have hEnd : q₀ 1=(γ : SL(2,ℝ)) • q₀ 0 := by
    change q 1=γ • q 0
    simpa only [zero_add] using hDeck 0
  let fixed := π ⁻¹' (⋃ i, (placed i).trace)
  have hFixed : Disjoint (π '' fixed) (π '' Ω) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hV
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact disjoint_left.mp (hProtect i) hi hV
  have hStart : (fermiFrameChart frame (R.deck • q R.start)).1=r := by
    rcases R.feet with h|h
    · rw [h.1,fermiFrameChart_apply_fermiPoint]
    · rw [h.1,fermiFrameChart_apply_fermiPoint]
  have hFinish : (fermiFrameChart frame (R.deck • q R.finish)).1=r := by
    rcases R.feet with h|h
    · rw [h.2,fermiFrameChart_apply_fermiPoint]
    · rw [h.2,fermiFrameChart_apply_fermiPoint]
  obtain ⟨M,p,hP,hPDeck,hPC,hPR,hPS,hFix,hGerm,hPFin,hCount⟩ :=
    exists_actual_periodic_crossing_removal_of_clean_fermi_cap f hf q hq hReg hProj hProjSimple γ hDeck
      f hf q₀ hProj γ hEnd hγ huv hrTube k Ω hΩ hInj hInside fixed hFixed
      R hK hF hInt hOff (hTrans R.deck R.start hStart) (hTrans R.deck R.finish hFinish) hFin
  refine ⟨M,p,hP,hPDeck,hPC,hPR,hPS,?_,?_,
    transverse_actual_fermi_crossings_of_unchanged_lift_germs frame r p q hTrans hGerm,hPFin,hCount⟩
  · intro x
    rw [hP x,M.coverLift_projected]
    exact M.mapsTo_actual_cut_interior 1 (hOldInterior (hTrace ▸ mem_range_self (f := π ∘ q) x))
  · intro i t x hx
    exact hFix t x (mem_iUnion.mpr ⟨i,hx⟩)


end WP.Spectral.RelativeGeodesic

end ActualOrderedFermiCrossingRemoval

noncomputable section PeriodicCrossingOrder

/-! Keep the actual crossing parameters in chronological order across the
written period seam. -/

set_option autoImplicit false

open Set

namespace WP.Spectral.RelativeGeodesic

/-- Sort the actual crossing times in one period and extend them by the
original unit parameter period. Consecutive integer indices describe all
consecutive real crossing times, including those crossing the seam. -/
theorem exists_periodic_crossing_order (S : Finset ℝ) (hS : S.Nonempty)
    (hUnit : ∀ x ∈ S, x ∈ Ico (0 : ℝ) 1) :
    ∃ e : ℤ → ℝ, StrictMono e ∧
      (∀ i, e (i + (S.card : ℤ)) = e i + 1) ∧
      range e = {x | ∃ t ∈ S, ∃ n : ℤ, x = t + n} := by
  let N := (S.card : ℤ)
  have hN : 0 < N := by
    change 0 < (S.card : ℤ)
    exact_mod_cast Finset.card_pos.mpr hS
  have hR0 (i : ℤ) : 0 ≤ i % N := Int.emod_nonneg _ hN.ne'
  have hRN (i : ℤ) : i % N < N := Int.emod_lt_of_pos _ hN
  let idx (i : ℤ) : Fin S.card := ⟨(i % N).toNat, by
    have := hR0 i
    have := hRN i
    omega⟩
  let t (i : ℤ) : ℝ := S.orderEmbOfFin rfl (idx i)
  have hMem (i : ℤ) : t i ∈ S := S.orderEmbOfFin_mem rfl _
  let e (i : ℤ) : ℝ := t i + (i / N : ℤ)
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i j hij
    have hDiv := Int.ediv_le_ediv hN hij.le
    obtain hlt | he := lt_or_eq_of_le hDiv
    · have hd : ((i / N : ℤ) : ℝ) + 1 ≤ ((j / N : ℤ) : ℝ) := by
        exact_mod_cast (Int.add_one_le_iff.mpr hlt)
      change t i + ((i / N : ℤ) : ℝ) < t j + ((j / N : ℤ) : ℝ)
      linarith [(hUnit _ (hMem i)).2, (hUnit _ (hMem j)).1]
    · have hMod : i % N < j % N := by
        rw [Int.emod_def, Int.emod_def, he]
        omega
      have hIdx : idx i < idx j := by
        change (i % N).toNat < (j % N).toNat
        have := hR0 i
        omega
      have ht : t i < t j := (S.orderEmbOfFin rfl).strictMono hIdx
      change t i + ((i / N : ℤ) : ℝ) < t j + ((j / N : ℤ) : ℝ)
      rw [he]
      exact add_lt_add_left ht _
  · intro i
    have hi : idx (i + N) = idx i := by
      apply Fin.ext
      simp only [idx, Int.add_emod_right]
    have hq : (i + N) / N = i / N + 1 := by
      rw [show i + N = 1 * N + i by simp [add_comm], Int.mul_add_ediv_right _ _ hN.ne']
      exact add_comm 1 _
    change t (i + N) + (((i + N) / N : ℤ) : ℝ) = t i + ((i / N : ℤ) : ℝ) + 1
    simp only [t, hi, hq, Int.cast_add, Int.cast_one, add_assoc]
  · ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨t i, hMem i, i / N, rfl⟩
    · rintro ⟨a, ha, n, rfl⟩
      have hAmong : a ∈ (↑S : Set ℝ) := ha
      rw [← S.range_orderEmbOfFin rfl] at hAmong
      obtain ⟨j, hj⟩ := hAmong
      have hJ0 : 0 ≤ (j.val : ℤ) := Int.natCast_nonneg _
      have hJN : (j.val : ℤ) < N := by
        change (j.val : ℤ) < (S.card : ℤ)
        exact_mod_cast j.isLt
      let i := n * N + (j.val : ℤ)
      have hIdx : idx i = j := by
        apply Fin.ext
        change ((n * N + (j.val : ℤ)) % N).toNat = j.val
        rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hJ0 hJN, Int.toNat_natCast]
      have hDiv : i / N = n := by
        dsimp only [i]
        rw [Int.mul_add_ediv_right _ _ hN.ne', Int.ediv_eq_zero_of_lt hJ0 hJN, add_zero]
      exact ⟨i, by simp only [e, t, hIdx, hDiv, hj]⟩


end WP.Spectral.RelativeGeodesic

end PeriodicCrossingOrder

noncomputable section ActualRepeatedFermiCrossingElimination

/-! Finite rerendering of the actual crossing list until the original
lift misses its physical Fermi rail entirely. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

open Filter Function Metric Set
open scoped ContDiff MatrixGroups Topology UpperHalfPlane
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Topology.SimpleLoopPrimitive
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortFillingGeometry

namespace WP.Spectral.RelativeGeodesic

private theorem exists_current_periodic_crossing_list {X : Type*}
    (h : ℝ → X) (hPer : Periodic h 1) (rail : Set X)
    (hFin : (Ico (0 : ℝ) 1 ∩ h ⁻¹' rail).Finite)
    (hNe : (Ico (0 : ℝ) 1 ∩ h ⁻¹' rail).Nonempty) :
    ∃ (n : ℕ) (event : ℤ → ℝ), 0<n ∧ StrictMono event ∧
      (∀ i, event (i+(n:ℤ))=event i+1) ∧ range event = h ⁻¹' rail := by
  classical
  let S := hFin.toFinset
  have hS : S.Nonempty := by
    obtain ⟨t,ht⟩ := hNe
    exact ⟨t,hFin.mem_toFinset.mpr ht⟩
  have hUnit (t : ℝ) (ht : t∈S) : t∈Ico (0:ℝ) 1 := (hFin.mem_toFinset.mp ht).1
  obtain ⟨event,hEvent,hDeck,hRange⟩ := exists_periodic_crossing_order S hS hUnit
  refine ⟨S.card,event,Finset.card_pos.mpr hS,hEvent,hDeck,?_⟩
  rw [hRange]
  ext x
  constructor
  · rintro ⟨t,ht,n,rfl⟩
    change h (t+(n:ℝ))∈rail
    have he := (hPer.int_mul n) t
    rw [mul_one] at he
    exact he.symm ▸ (hFin.mem_toFinset.mp ht).2
  · intro hx
    let n : ℤ := ⌊x⌋
    let t := x-(n:ℝ)
    have ht : t∈Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le x),
      sub_lt_iff_lt_add.mpr (by rw [add_comm]; exact Int.lt_floor_add_one x)⟩
    have he : h t=h x := by simpa only [t,mul_one] using hPer.sub_int_mul_eq (x := x) n
    have hx' : h x ∈ rail := hx
    have ht' : h t ∈ rail := by rw [he]; exact hx'
    exact ⟨t,hFin.mem_toFinset.mpr ⟨ht,ht'⟩,n,(sub_add_cancel x (n:ℝ)).symm⟩

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z∈cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

private theorem original_physical_fermi_rail_period_image
    (γ : Γ) (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|) (r : ℝ) :
    let frame := conjugator γ hγ
    let rail (s : ℝ) := π (frame • fermiPoint r s)
    range rail = rail '' Icc 0 (translationLength (γ : SL(2,ℝ))) := by
  let frame := conjugator γ hγ
  let ell := translationLength (γ : SL(2,ℝ))
  let rail (s : ℝ) := π (frame • fermiPoint r s)
  have hEll : 0<ell := translationLength_pos γ hγ
  have hPer : Periodic rail ell := by
    intro s
    change π (frame • fermiPoint r (s+ell))=π (frame • fermiPoint r s)
    rw [←fermiPoint_deck_angular_step (γ : SL(2,ℝ)) hγ r s]
    exact OrbitSurface.projection_smul Γ γ (frame • fermiPoint r s)
  apply Subset.antisymm _ (image_subset_range _ _)
  rintro _ ⟨s,rfl⟩
  let t := toIcoMod hEll 0 s
  have ht : t∈Ico 0 ell := toIcoMod_mem_Ico' hEll s
  have he := (hPer.zsmul (toIcoDiv hEll 0 s)) t
  change rail (toIcoMod hEll 0 s + toIcoDiv hEll 0 s • ell)=rail t at he
  rw [toIcoMod_add_toIcoDiv_zsmul] at he
  exact ⟨t,Ico_subset_Icc_self ht,he.symm⟩

include hz in
/-- The repeated ambient motion completely avoids the original
reference rail, keeping the same parametrized lift and fixing the
original protected curves simultaneously throughout the motion. -/
theorem exists_actual_cut_motion_avoiding_fermi_rail_by_crossing_elimination {ι : Type*} [Finite ι]
    (P : SurfaceGroup) (l : SL2Lift (Deck P)) (hΔ : Δ≤l.group)
    (q : ℝ → ℍ) (γ : Γ) (hDeck : ∀ t, q (t+1)=γ • q t)
    (hγ : 2 < |Matrix.trace (γ : SL(2,ℝ)).val|)
    (H : ℍ ≃ₜ ℍ) (hEquiv : ∀ (δ : Γ) x, H (δ • x)=δ • H x)
    {a b r : ℝ} (hZero : 0∈Ioo a b) (hr : r∈Ioo a b)
    (hrTube : |r|<Real.arsinh (1/Real.sinh (translationLength (γ : SL(2,ℝ))/2)))
    (placed : ι → ClosedLoop (OrbitSurface Γ)) (hEssential : ∀ i, basedClass (placed i)≠1) :
    let frame := conjugator γ hγ
    let rail (s : ℝ) := frame • fermiPoint r s
    let Rail := range (π ∘ rail)
    let Fixed := π ⁻¹' (⋃ i, (placed i).trace)
    (∀ R s : ℝ, R∈Icc a b → R+r∈Icc a b →
      H (frame • fermiPoint R s)=frame • fermiPoint (R+r) s) →
    (∀ s, π (rail s)∈interior (imageDomain Γ C)) →
    (∀ i, Disjoint (placed i).trace Rail) →
    ContDiff ℝ ∞ (fun x => (q x : ℂ)) →
    (∀ x, deriv (fun y => (q y : ℂ)) x≠0) →
    InjOn (π ∘ q) (Ico (0 : ℝ) 1) →
    (∀ x, π (q x)∈interior (imageDomain Γ C)) →
    (∀ i, Disjoint (placed i).trace (range (π ∘ q))) →
    (∀ (δ : Γ) t, (fermiFrameChart frame (δ • q t)).1=r →
      deriv (fun x => (fermiFrameChart frame (δ • q x)).1) t≠0) →
    (Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹' Rail).Finite →
    ∃ (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      (∀ x, M.coverLift (1,q x)=p x) ∧ (∀ x, p (x+1)=γ • p x) ∧
      (∀ i (t : unitInterval) x, π x∈(placed i).trace → M.coverLift (t,x)=x) ∧
      Disjoint (range (π ∘ p)) Rail ∧
      ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧ (∀ x, π (p x)∈interior (imageDomain Γ C)) := by
  let frame := conjugator γ hγ
  let rail (s : ℝ) := frame • fermiPoint r s
  let Rail := range (π ∘ rail)
  let Fixed := π ⁻¹' (⋃ i, (placed i).trace)
  let Good (p : ℝ → ℍ) :=
    ContDiff ℝ ∞ (fun x => (p x : ℂ)) ∧ (∀ x, deriv (fun y => (p y : ℂ)) x≠0) ∧
    InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧ (∀ x, π (p x)∈interior (imageDomain Γ C)) ∧
    (∀ i, Disjoint (placed i).trace (range (π ∘ p))) ∧
    ∀ (δ : Γ) t, (fermiFrameChart frame (δ • p t)).1=r →
      deriv (fun x => (fermiFrameChart frame (δ • p x)).1) t≠0
  dsimp only
  intro hTranslate hRailIn hAvoidRail hq hReg hSimple hIn hAvoid hTrans hFin
  let Cross (p : ℝ → ℍ) := Ico (0 : ℝ) 1 ∩ (π ∘ p) ⁻¹' Rail
  have hStep : ∀ p : ℝ → ℍ, Good p → (∀ x, p (x + 1) = γ • p x) →
      (Cross p).Finite → (Cross p).Nonempty →
      ∃ (A : CompactCutIsotopy Γ C) (p' : ℝ → ℍ), Good p' ∧
        (∀ x : ℝ, A.coverLift (1, p x) = p' x) ∧
        (∀ (t : unitInterval) z, z ∈ Fixed → A.coverLift (t, z) = z) ∧
        (Cross p').Finite ∧ (Cross p').ncard + 2 = (Cross p).ncard := by
    intro p hp hPDeck hPFin hNonempty
    obtain ⟨hpC,hpR,hpInj,hpIn,hpAvoid,hpTrans⟩ := hp
    have hpCont : Continuous p :=
      UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr hpC.continuous
    let fp := closedLoop_of_periodic_lift p hpCont γ hPDeck
    have hfp : fp.Simple := closedLoop_of_periodic_lift_simple p hpCont γ hPDeck hpInj
    have hfpLift (s : unitInterval) : π (p s.val)=fp.map s := rfl
    have hfpIn : fp.trace⊆interior (imageDomain Γ C) := by
      rintro _ ⟨x,rfl⟩
      exact hpIn x.val
    have hfpAvoid (i : ι) : Disjoint (placed i).trace fp.trace :=
      (hpAvoid i).mono_right (by rintro _ ⟨x,rfl⟩; exact ⟨x.val,rfl⟩)
    have hPer : Periodic (π ∘ p) 1 := by
      intro x
      change π (p (x+1))=π (p x)
      rw [hPDeck]
      exact OrbitSurface.projection_smul Γ γ (p x)
    obtain ⟨n,event,hn,hStrict,hEventDeck,hRange⟩ :=
      exists_current_periodic_crossing_list (π ∘ p) hPer Rail hPFin hNonempty
    have hEvents (x : ℝ) : π (p x)∈(π ∘ rail) '' Icc 0 (translationLength (γ : SL(2,ℝ))) ↔
        x∈range event := by
      have hRail : range (π ∘ rail) = (π ∘ rail) '' Icc 0 (translationLength (γ : SL(2, ℝ))) :=
        original_physical_fermi_rail_period_image Δ F z γ hγ r
      rw [← hRail, hRange] <;> rfl
    have hSmooth (δ : Γ) : ContDiff ℝ 1 (fun x => (fermiFrameChart frame (δ • p x)).1) := by
      obtain ⟨hC,_⟩ := contDiff_regular_actual_mobius_lift (δ : SL(2,ℝ)) p hpC hpR
      have he := originalFermiSecantChart_contDiff_curve frame (fun x => δ • p x) hC
      exact (Complex.imCLM.contDiff.comp he).of_le (by simp)
    obtain ⟨A,p',hA,hDeck',hC',hR',hS',hIn',hProtect,hTrans',hFin',hDrop⟩ :=
      exists_actual_cut_crossing_removal_of_ordered_fermi_crossings Δ F z hz
        P l hΔ fp hfp p hpC hpR hpCont hfpLift γ hPDeck hγ H hEquiv hZero hr hrTube
        event hStrict hn hEventDeck hfpIn placed hEssential hfpAvoid
        hTranslate hSmooth hpTrans hEvents hRailIn hAvoidRail hPFin
    have hAvoid' (i : ι) : Disjoint (placed i).trace (range (π ∘ p')) := by
      apply disjoint_left.mpr
      rintro x hx ⟨t,ht⟩
      obtain ⟨y,hy⟩ := (OrbitSurface.isOpenQuotientMap_projection Γ).surjective x
      have hy' : π y ∈ (placed i).trace := by rw [hy]; exact hx
      have hFix := hProtect i 1 y hy'
      have hAx : A.map ((1 : unitInterval) : ℝ) x = x := by
        have he := A.coverLift_projected 1 y
        rw [hFix,hy] at he
        exact he.symm
      have hEqu : A.map ((1 : unitInterval) : ℝ) (π (p t)) = x := by
        change π (p' t)=x at ht
        rw [hA t,A.coverLift_projected] at ht
        exact ht
      have he : π (p t) = x := (A.map ((1 : unitInterval) : ℝ)).injective (hEqu.trans hAx.symm)
      exact disjoint_left.mp (hpAvoid i) hx ⟨t,he⟩
    refine ⟨A,p',⟨hC',hR',hS',hIn',hAvoid',hTrans'⟩,fun x => (hA x).symm,?_,hFin',hDrop⟩
    intro t x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact hProtect i t x hi
  obtain ⟨M, p, hPgood, hM, hFix, hPdeck, hNo⟩ :=
    exists_actual_cutfamily_motion_of_fermi_crossing_descent Rail γ Fixed Good q
      ⟨hq, hReg, hSimple, hIn, hAvoid, hTrans⟩ hDeck hFin hStep
  exact ⟨M, p, hM, hPdeck, fun i t x hx => hFix t x (mem_iUnion.mpr ⟨i, hx⟩), hNo,
    hPgood.1, hPgood.2.1, hPgood.2.2.1, hPgood.2.2.2.1⟩


end WP.Spectral.RelativeGeodesic

end ActualRepeatedFermiCrossingElimination


noncomputable section RegularHeights

/-! A common transverse height for the original curves and their deck translates. -/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.Spectral.RelativeGeodesic

private theorem scalarCriticalValues_null {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    volume (f '' {t : ℝ | deriv f t = 0}) = 0 := by
  apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun t => ContinuousLinearMap.toSpanSingleton ℝ (deriv f t))
  · intro t _
    exact (hf t).hasDerivAt.hasFDerivAt.hasFDerivWithinAt
  · intro t ht
    change deriv f t = 0 at ht
    simpa only [ContinuousLinearMap.det_toSpanSingleton] using ht

/-- Any open interval contains a common regular value of a countable
family of differentiable real functions, including deck translates. -/
theorem exists_common_regularHeight {ι : Type*} [Countable ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, Differentiable ℝ (f i))
    {a b : ℝ} (hab : a < b) :
    ∃ h ∈ Ioo a b, ∀ i t, f i t = h → deriv (f i) t ≠ 0 := by
  let bad : Set ℝ := ⋃ i, f i '' {t : ℝ | deriv (f i) t = 0}
  have hBad : volume bad = 0 :=
    measure_iUnion_null_iff.mpr (fun i => scalarCriticalValues_null (hf i))
  have hExists : ∃ h ∈ Ioo a b, h ∉ bad := by
    by_contra hNone
    have hSub : Ioo a b ⊆ bad := by
      intro h hh
      by_contra hGood
      exact hNone ⟨h, hh, hGood⟩
    have hZero := measure_mono_null hSub hBad
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hZero
    exact (not_le_of_gt (sub_pos.mpr hab)) hZero
  obtain ⟨h, hh, hGood⟩ := hExists
  refine ⟨h, hh, fun i t ht hCrit => hGood ?_⟩
  exact mem_iUnion.mpr ⟨i, t, hCrit, ht⟩

/-- On a compact parameter set every regular level of a `C¹` real
function is attained only finitely often. -/
theorem finite_regularHeight_preimage {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    {K : Set ℝ} (hK : IsCompact K) (h : ℝ)
    (hReg : ∀ t ∈ K, f t = h → deriv f t ≠ 0) :
    (K ∩ f ⁻¹' {h}).Finite := by
  apply (hK.inter_right (isClosed_singleton.preimage hf.continuous)).finite
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  have hFx : f x = h := hx.2
  have hDer := hf.hasStrictDerivAt (x := x) one_ne_zero
  have hNZ := hReg x hx.1 hFx
  let inv := hDer.localInverse f (deriv f x) x hNZ
  have hLocal : ∀ᶠ y in 𝓝 x, inv (f y) = y := hDer.eventually_left_inverse hNZ
  obtain ⟨U, hU, hOpen, hxU⟩ := mem_nhds_iff.mp hLocal
  refine ⟨U, hOpen, ?_⟩
  ext y
  constructor
  · intro hy
    have hFy : f y = h := hy.2.2
    have hXY : y = x := (hU hy.1).symm.trans
      ((congrArg inv (hFy.trans hFx.symm)).trans (hU hxU))
    exact mem_singleton_iff.mpr hXY
  · intro hy
    rw [mem_singleton_iff.mp hy]
    exact ⟨hxU, hx⟩


end WP.Spectral.RelativeGeodesic

end RegularHeights

noncomputable section ActualFermiReferenceCrossings

/-! Finite transverse crossings with the actual original contour family. -/

set_option autoImplicit false

open Filter Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar

namespace WP.Spectral.RelativeGeodesic

/-- Read the signed Fermi radius of the actual lift in a chosen SL frame. -/
def originalLiftFermiRadius (frame : SL(2, ℝ)) (q : ℝ → ℍ) : ℝ → ℝ :=
  fun s => (fermiCoordinates (frame⁻¹ • q s)).1

private theorem originalLiftFermiRadius_smooth (frame : SL(2, ℝ)) (q : ℝ → ℍ)
    (hq : ContDiff ℝ ∞ (fun s => (q s : ℂ))) :
    ContDiff ℝ ∞ (originalLiftFermiRadius frame q) := by
  have hM : ContDiff ℝ ∞ (fun s => ((frame⁻¹ • q s : ℍ) : ℂ)) :=
    contDiff_iff_contDiffAt.mpr fun s => contDiffAt_moebius_curve frame⁻¹
      (hq.contDiffAt (x := s))
  have hRe : ContDiff ℝ ∞ (fun s => (frame⁻¹ • q s : ℍ).re) :=
    Complex.reCLM.contDiff.comp hM
  have hIm : ContDiff ℝ ∞ (fun s => (frame⁻¹ • q s : ℍ).im) :=
    Complex.imCLM.contDiff.comp hM
  exact Real.contDiff_arsinh.comp (hRe.div hIm fun s => (frame⁻¹ • q s : ℍ).im_ne_zero)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- In each open radius interval there is a reference Fermi track
transverse to all actual deck translates of the original contour lifts.
Its original projected intersection parameters in one period are finite. -/
theorem exists_finite_transverse_fermiReference {ι : Type*} [Finite ι]
    (q : ι → ℝ → ℍ) (hq : ∀ i, ContDiff ℝ ∞ (fun s => (q i s : ℂ)))
    (frame : SL(2, ℝ)) (period : ℝ) {a b : ℝ} (hab : a < b) :
    ∃ r ∈ Ioo a b,
      (∀ i (γ : Γ) t, originalLiftFermiRadius frame (fun s => γ • q i s) t = r →
        deriv (originalLiftFermiRadius frame (fun s => γ • q i s)) t ≠ 0) ∧
      ∀ i, (Icc (0 : ℝ) 1 ∩ (OrbitSurface.projection Γ ∘ q i) ⁻¹'
        ((fun u : ℝ => OrbitSurface.projection Γ (frame • fermiPoint r u)) ''
          Icc 0 period)).Finite := by
  let f (i : ι × Γ) := originalLiftFermiRadius frame (fun s => i.2 • q i.1 s)
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := by
    intro i
    apply originalLiftFermiRadius_smooth
    exact contDiff_iff_contDiffAt.mpr fun s => contDiffAt_moebius_curve
      (i.2 : SL(2, ℝ)) ((hq i.1).contDiffAt (x := s))
  obtain ⟨r, hr, hReg⟩ := exists_common_regularHeight f
    (fun i => (hf i).differentiable (by simp)) hab
  refine ⟨r, hr, fun i γ t => hReg (i, γ) t, ?_⟩
  intro i
  let J := q i '' Icc (0 : ℝ) 1
  let track (u : ℝ) : ℍ := frame • fermiPoint r u
  let K := track '' Icc 0 period
  have hJ : IsCompact J := isCompact_Icc.image
    (UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr (hq i).continuous)
  have hTrack : Continuous track := (isometry_smul ℍ frame).continuous.comp
    (fermiChart.symm.continuous.comp (continuous_const.prodMk continuous_id))
  have hK : IsCompact K := isCompact_Icc.image hTrack
  let D : Set Γ := {γ | (((fun z : ℍ => γ • z) '' J) ∩ K).Nonempty}
  have hD : D.Finite := ProperlyDiscontinuousSMul.finite_disjoint_inter_image hJ hK
  have hF : (⋃ γ ∈ D, Icc (0 : ℝ) 1 ∩ f (i, γ) ⁻¹' {r}).Finite :=
    hD.biUnion fun γ _ => finite_regularHeight_preimage ((hf (i, γ)).of_le (by simp))
      isCompact_Icc r (fun t _ => hReg (i, γ) t)
  apply hF.subset
  rintro t ⟨ht, u, hu, hProj⟩
  have hEqual : OrbitSurface.projection Γ (q i t) = OrbitSurface.projection Γ (track u) :=
    hProj.symm
  obtain ⟨γ, hγ⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp hEqual
  have hγD : γ ∈ D := by
    refine ⟨track u, ⟨⟨q i t, ⟨t, ht, rfl⟩, hγ⟩, ?_⟩⟩
    exact ⟨u, hu, rfl⟩
  refine mem_iUnion₂.mpr ⟨γ, hγD, ht, ?_⟩
  change (fermiCoordinates (frame⁻¹ • ((γ : SL(2, ℝ)) • q i t))).1 = r
  change ((γ : SL(2, ℝ)) • q i t) = frame • fermiPoint r u at hγ
  rw [hγ, inv_smul_smul, fermiCoordinates_point]


end WP.Spectral.RelativeGeodesic

end ActualFermiReferenceCrossings

noncomputable section ActualFermiRailTranslation

set_option autoImplicit false

open Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.FermiCollar WP.External.ShortLoopStraighteningGeometry

namespace WP.Spectral.RelativeGeodesic

/-- Translate the original rail through its genuine Fermi collar in the
ambient orbit surface. The rendering lift can subsequently be used on
the original cut even when the central rail itself lies on a cuff. -/
theorem exists_equivariant_fermi_rail_translation
    {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (lift : C(unitInterval, ℍ)) (hlift : ∀ t, OrbitSurface.projection Γ (lift t) = f.map t)
    (γ : Γ) (hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (ρ r a b : ℝ) (hLower : -ρ < a) (hab : a ≤ b) (hUpper : b < ρ)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) :
    let frame := conjugator γ hγ
    ∃ H : ℍ ≃ₜ ℍ, (∀ (δ : Γ) x, H (δ • x) = δ • H x) ∧
      ∀ R s : ℝ, R ∈ Icc a b → R + r ∈ Icc a b →
        H (frame • fermiPoint R s) = frame • fermiPoint (R + r) s := by
  let frame := conjugator γ hγ
  let L := (-ρ + a) / 2
  let U := (b + ρ) / 2
  let d (t : ℝ) := Real.smoothTransition t * r
  have hL : L < a := by dsimp [L]; linarith only [hLower]
  have hU : b < U := by dsimp [U]; linarith only [hUpper]
  have hSupport : Icc L U ⊆ {x : ℝ | |x| < ρ} := by
    intro x hx
    change |x| < ρ
    rw [abs_lt]
    have hLeft := hx.1
    have hRight := hx.2
    dsimp [L] at hLeft
    dsimp [U] at hRight
    exact ⟨by linarith only [hLeft, hLower], by linarith only [hRight, hUpper]⟩
  have hd : ContDiff ℝ (⊤ : ℕ∞) d := Real.smoothTransition.contDiff.mul contDiff_const
  have hd0 : d 0 = 0 := by simp [d, Real.smoothTransition.zero]
  have hd1 : d 1 = r := by simp [d, Real.smoothTransition.one]
  have hNorm (t : ℝ) : |d t| ≤ |r| := by
    rw [show d t = Real.smoothTransition t * r from rfl, abs_mul,
      abs_of_nonneg (Real.smoothTransition.nonneg t)]
    exact mul_le_of_le_one_left (abs_nonneg r) (Real.smoothTransition.le_one t)
  obtain ⟨F, hF0, hFSmooth, hFInv, hFixed, hTranslate⟩ :=
    exists_supported_line_translation hL hab hU d hd hd0 (abs_nonneg r) hNorm
  have hWhole : imageDomain Γ (univ : Set ℍ) = univ :=
    image_univ.trans (range_eq_univ.mpr (OrbitSurface.projection_surjective Γ))
  have hInside : ∀ R ∈ Icc L U, ∀ s : ℝ,
      OrbitSurface.projection Γ (frame • fermiPoint R s) ∈ interior (imageDomain Γ univ) := by
    intro R _ s
    rw [hWhole, interior_univ]
    exact mem_univ _
  obtain ⟨M, _, hAction⟩ := exists_actual_fermi_radial_motion (C := univ) Γ
    f hf lift hlift γ hEnd hγ ρ hρ (Icc L U) isCompact_Icc hSupport hInside
    F hF0 hFSmooth hFInv (fun t R hR => hFixed t R (fun h => hR (Ioo_subset_Icc_self h)))
  obtain ⟨H, _, hEquiv, _, hRender⟩ :=
    M.exists_fermi_rail_rendering frame ρ F hF0 hFSmooth.continuous hAction
  refine ⟨H, hEquiv, ?_⟩
  intro R s hR hR'
  have hRρ : |R| < ρ := hSupport ⟨hL.le.trans hR.1, hR.2.trans hU.le⟩
  have he : F 1 R = R + r := by
    simpa only [hd1] using hTranslate 1 R hR (by simpa only [hd1] using hR')
  rw [hRender R s hRρ, he]

end WP.Spectral.RelativeGeodesic

end ActualFermiRailTranslation

noncomputable section ActualRegularRailAvoidance

set_option autoImplicit false

open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel ConvexDomain FiniteCut PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.FermiCollar WP.Topology.SimpleLoopPrimitive
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

namespace WP.Spectral.RelativeGeodesic

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- Choose an actual transverse reference rail in the prescribed band,
render it by the original Fermi collar motion, and remove all intersections
while fixing the prescribed non-null contours. -/
theorem exists_actual_cut_motion_avoiding_a_regular_fermi_rail {ι : Type*} [Finite ι]
    (P : SurfaceGroup) (l : SL2Lift (Deck P)) (hΔ : Δ ≤ l.group)
    (q : ℝ → ℍ) (γ : Γ) (hDeck : ∀ t, q (t + 1) = γ • q t)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hq : ContDiff ℝ ∞ (fun x => (q x : ℂ)))
    (hReg : ∀ x, deriv (fun y => (q y : ℂ)) x ≠ 0)
    (hSimple : InjOn (π ∘ q) (Ico (0 : ℝ) 1))
    (hInterior : ∀ x, π (q x) ∈ interior (imageDomain Γ C))
    (placed : ι → ClosedLoop (OrbitSurface Γ)) (hEssential : ∀ i, basedClass (placed i) ≠ 1)
    (hProtect : ∀ i, Disjoint (placed i).trace (range (π ∘ q)))
    (ρ a b lo hi : ℝ) (hLower : -ρ < a) (hZero : 0 ∈ Ioo a b) (hUpper : b < ρ)
    (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2)))
    (hLoHi : lo < hi) (hBand : Ioo lo hi ⊆ Ioo a b) :
    let frame := conjugator γ hγ
    let Rail (r : ℝ) := range (fun s : ℝ => π (frame • fermiPoint r s))
    (∀ r ∈ Ioo lo hi, ∀ s : ℝ, π (frame • fermiPoint r s) ∈ interior (imageDomain Γ C)) →
    (∀ r ∈ Ioo lo hi, ∀ i, Disjoint (placed i).trace (Rail r)) →
    ∃ (r : ℝ) (M : CompactCutIsotopy Γ C) (p : ℝ → ℍ),
      r ∈ Ioo lo hi ∧ (∀ t, M.coverLift (1, q t) = p t) ∧
      (∀ t, p (t + 1) = γ • p t) ∧
      (∀ i (t : unitInterval) x, π x ∈ (placed i).trace → M.coverLift (t, x) = x) ∧
      Disjoint (range (π ∘ p)) (Rail r) ∧ ContDiff ℝ ∞ (fun t => (p t : ℂ)) ∧
      (∀ t, deriv (fun s => (p s : ℂ)) t ≠ 0) ∧
      InjOn (π ∘ p) (Ico (0 : ℝ) 1) ∧ ∀ t, π (p t) ∈ interior (imageDomain Γ C) := by
  let frame := conjugator γ hγ
  let period := translationLength (γ : SL(2, ℝ))
  dsimp only
  intro hRailInterior hRailAvoid
  obtain ⟨r, hr, hTransverse, hFinite⟩ :=
    exists_finite_transverse_fermiReference Γ (fun _ : Unit => q) (fun _ => hq) frame period hLoHi
  have hr' := hBand hr
  have hRTube : |r| < Real.arsinh (1 / Real.sinh (period / 2)) :=
    (abs_lt.mpr ⟨hLower.trans hr'.1, hr'.2.trans hUpper⟩).trans_le hρ
  have hCont : Continuous q :=
    UpperHalfPlane.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr hq.continuous
  let f := closedLoop_of_periodic_lift q hCont γ hDeck
  have hf : f.Simple := closedLoop_of_periodic_lift_simple q hCont γ hDeck hSimple
  let lift : C(unitInterval, ℍ) := ⟨fun t => q t.val, hCont.comp continuous_subtype_val⟩
  have hEnd : lift 1 = (γ : SL(2, ℝ)) • lift 0 := by
    change q 1 = (γ : SL(2, ℝ)) • q 0
    have h := hDeck 0
    change q (0 + 1) = (γ : SL(2, ℝ)) • q 0 at h
    simpa only [zero_add] using h
  obtain ⟨H, hEquivariant, hTranslate⟩ := exists_equivariant_fermi_rail_translation
    f hf lift (fun _ => rfl) γ hEnd hγ ρ r a b hLower (hZero.1.trans hZero.2).le hUpper hρ
  have hFin : (Ico (0 : ℝ) 1 ∩ (π ∘ q) ⁻¹'
      range (π ∘ fun s : ℝ => frame • fermiPoint r s)).Finite := by
    have hRail : range (π ∘ fun s : ℝ => frame • fermiPoint r s) =
        (fun s : ℝ => π (frame • fermiPoint r s)) '' Icc 0 period :=
      original_physical_fermi_rail_period_image Δ F z γ hγ r
    rw [hRail]
    exact (hFinite ()).subset (fun _ ht => ⟨Ico_subset_Icc_self ht.1, ht.2⟩)
  obtain ⟨M, p, hMotion⟩ :=
    exists_actual_cut_motion_avoiding_fermi_rail_by_crossing_elimination Δ F z hz
      P l hΔ q γ hDeck hγ H hEquivariant hZero hr' hRTube placed hEssential
      hTranslate (hRailInterior r hr) (hRailAvoid r hr) hq hReg hSimple hInterior hProtect
      (hTransverse ()) hFin
  exact ⟨r, M, p, hr, hMotion⟩

end WP.Spectral.RelativeGeodesic

end ActualRegularRailAvoidance
