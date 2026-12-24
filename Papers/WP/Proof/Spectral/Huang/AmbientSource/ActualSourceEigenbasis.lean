import Papers.WP.Proof.Spectral.Huang.AmbientSource.CutoffOperator
import Papers.WP.Proof.Spectral.Huang.AmbientFullMultiplicity.Transport
import Papers.WP.Proof.Spectral.Huang.AmbientSource.PhysicalContinuousMultiplier

/-! Identify the physical Borel cutoff's transport with the original full
multiplicity eigenbasis on the same quotient. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.AmbientMultiplicity

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.AmbientSpectral WP.V5.Spectral WP.V5.Spectral.ActualDomination
open WP.V5.Spectral.FullMultiplicity WP.V5.Spectral.HuangContinuous WP.V5.Spectral.DetectorProof
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.PartialSpectral WP.V5.Task2.CriticalMoving.Wrappers
open WP.Geometry.HyperbolicModel Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) {hc : CompleteAmbient A} (B : SourceBundle A hc)
  (W : ClassicalWPSource B) (g n : ℕ) (hs : WP.Stable g n)
  (X : G.Moduli g n (fun _ => 0))

local notation "F" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "l" => sourceLift W g n hs X
local notation "reg" => B.regularity g n hs X
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "U" => sourceNativeL2Equiv F (hc g n X) l
local notation "M" => sourceL2Map F (hc g n X) reg l
  (B.geometry g n hs X) (B.areaCompatibility g n hs X)

/-- The two physical L² transports agree because both quotient isometries
send the same covering class to the same point of the original surface. -/
theorem nativeL2Equiv_eq_sourceL2Map (v : ActualPDE.L2Space Γ) :
    U v = M v := by
  let e := (WP.V5.Stage1.CoherentLift.sourceIsometry F (hc g n X) l).toHomeomorph.toMeasurableEquiv
  let f := (slSourceIsometry F (hc g n X) reg l).toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e (ActualPDE.surfaceArea Γ) (QuotientSurface.area F) :=
    WP.V5.Stage1.CoherentLift.sourceIsometry_area F (hc g n X) l
  have hf : MeasurePreserving f (ActualPDE.surfaceArea Γ) (QuotientSurface.area F) :=
    slSource_area F (hc g n X) reg l (B.geometry g n hs X) (B.areaCompatibility g n hs X)
  have hp (q : OrbitSurface Γ) : e q = f q := by
    obtain ⟨z, rfl⟩ := OrbitSurface.projection_surjective Γ q
    change WP.V5.Stage1.CoherentLift.sourceIsometry F (hc g n X) l
      (OrbitSurface.projection Γ z) =
      slSourceIsometry F (hc g n X) reg l (OrbitSurface.projection Γ z)
    rw [WP.V5.Stage1.CoherentLift.sourceIsometry_projection, slSource_projection]
  have hinv (q : QuotientSurface.Point F) : e.symm q = f.symm q := by
    apply e.injective
    rw [e.apply_symm_apply, hp, f.apply_symm_apply]
  change Lp.compMeasurePreservingₗᵢ ℂ e.symm (he.symm e) v =
    Lp.compMeasurePreservingₗᵢ ℂ f.symm (hf.symm f) v
  apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving v (he.symm e),
    Lp.coeFn_compMeasurePreserving v (hf.symm f)] with q h₁ h₂
  exact h₁.trans ((congrArg (fun x : OrbitSurface Γ => v x) (hinv q)).trans h₂.symm)


/-- The original enumeration at one positive subquarter eigenvalue is
the image of a genuine orthonormal basis of the same actual eigenspace
under the physical transport used in the Borel trace. -/
theorem actual_listed_eigenspace_orthonormalBasis
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
    (hGraph : SourceGraphCertificates W) (ell : ℝ) (hEll : 0 < ell) (hQuarter : ell < 1/4) :
    let _ : Finite (ExactIndex S X ell) := exactIndex_finite A S RH X ell hQuarter
    let _ : Fintype (ExactIndex S X ell) := Fintype.ofFinite _
    let K := eigenspace (ActualOperator.laplacian Γ (hGraph g n hs X)) ell
    ∃ e : OrthonormalBasis (ExactIndex S X ell) ℂ K,
      ∀ j, U (e j : ActualPDE.L2Space Γ) = exactVector A S RH X ell j := by
  dsimp only
  let _ : Finite (ExactIndex S X ell) := exactIndex_finite A S RH X ell hQuarter
  let _ : Fintype (ExactIndex S X ell) := Fintype.ofFinite _
  let K := eigenspace (ActualOperator.laplacian Γ (hGraph g n hs X)) ell
  let V := Submodule.span ℂ (range (exactVector A S RH X ell))
  let e := actualEigenspaceEquiv A S RH B W hGraph g n hs X ell hEll hQuarter
  have hMap (x : K) : ((e x : V) : Lp ℂ 2 (QuotientSurface.area F)) = M x.val := rfl
  let iso : K ≃ₗᵢ[ℂ] V := ⟨e, fun x => by
    change ‖((e x : V) : Lp ℂ 2 (QuotientSurface.area F))‖ = ‖x.val‖
    rw [hMap]
    exact (M).norm_map x.val⟩
  let v (j : ExactIndex S X ell) : V := ⟨exactVector A S RH X ell j, Submodule.subset_span ⟨j,rfl⟩⟩
  have hOn : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro i j
    exact (orthonormal_iff_ite.mp (exactVector_orthonormal A S RH X ell)) i j
  have hSpans : ⊤ ≤ Submodule.span ℂ (range v) := by
    rintro ⟨x,hx⟩ hxTop
    clear hxTop
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,rfl⟩ := hy
      exact Submodule.subset_span ⟨j,rfl⟩
    | zero => exact Submodule.zero_mem _
    | add y z hy hz ihy ihz => exact Submodule.add_mem _ ihy ihz
    | smul a y hy ih => exact Submodule.smul_mem _ a ih
  let sourceBasis : OrthonormalBasis (ExactIndex S X ell) ℂ V :=
    OrthonormalBasis.mk hOn hSpans
  refine ⟨sourceBasis.map iso.symm, fun j => ?_⟩
  rw [nativeL2Equiv_eq_sourceL2Map A B W g n hs X]
  have hBasis : e ((sourceBasis.map iso.symm) j) = sourceBasis j := by
    change iso ((sourceBasis.map iso.symm) j) = sourceBasis j
    simp only [OrthonormalBasis.map_apply, iso.apply_symm_apply]
  rw [← hMap, hBasis]
  simp [sourceBasis,v]


/-- The norm of an indexed mode after the physical Borel indicator
is exactly its original retained surface integral. -/
theorem actual_truncation_cutoff_exactVector_norm_sq
    (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
    (ell : ℝ) (j : ExactIndex S X ell) (Y : ℝ) (hY : 1 ≤ Y) :
    ‖actualTruncationCutoff A B W g n hs X Y hY (exactVector A S RH X ell j)‖^2 =
      ∫ p in truncation A B W g n hs X Y, Complex.normSq (RH.eigenfunction g n X j.val p)
        ∂(QuotientSurface.area F) := by
  let χ := actualTruncationCutoff A B W g n hs X Y hY
  let E := truncation A B W g n hs X Y
  let v := exactVector A S RH X ell j
  have hE : MeasurableSet E := (actual_truncation_area A B W g n hs X Y hY).1
  apply Complex.ofReal_injective
  change Complex.ofReal (‖χ v‖^2) =
    Complex.ofReal (∫ p in E, Complex.normSq (RH.eigenfunction g n X j.val p)
      ∂(QuotientSurface.area F))
  have hNorm : Complex.ofReal (‖χ v‖^2) = inner ℂ (χ v) (χ v) := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (χ v)).symm
  rw [hNorm, L2.inner_def]
  rw [← integral_complex_ofReal, ← integral_indicator hE]
  apply integral_congr_ae
  filter_upwards [actualTruncationCutoff_coe A B W g n hs X Y hY v,
    exactVector_coe A S RH X ell j] with p hcut hv
  change inner ℂ (χ v p) (χ v p) =
    E.indicator (fun q => (Complex.normSq (RH.eigenfunction g n X j.val q) : ℂ)) p
  rw [hcut]
  by_cases hp : p ∈ E
  · rw [indicator_of_mem hp, indicator_of_mem hp, hv]
    rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    simp

end WP.V5.AmbientMultiplicity
