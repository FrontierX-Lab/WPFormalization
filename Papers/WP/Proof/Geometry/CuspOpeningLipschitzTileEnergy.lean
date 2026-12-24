import Papers.WP.Proof.Geometry.CuspOpeningOldLipschitz
import Papers.WP.Proof.Geometry.ActualFramedCyclicWeak.ActualMoebiusWeakEnergy
import Papers.WP.Proof.Geometry.ActualWeakGradient.CompleteWeakEnergy

/-! For the original globally Lipschitz cutoff, Rademacher and the
classical derivative chain rule suffice on each surviving tile.
The proof obtains the actual conformal energy identity using only
verified real-variable lemmas. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal Topology

namespace WP.V5.CuspOpening
open WP.V5.Spectral.PlanarCutoffs (originalRealLift)
open WP.Geometry.HyperbolicModel
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The physical Poincare density of the genuine coordinate line
derivatives of a real cutoff. -/
def openingLineEnergyDensity (F : Plane → ℝ) (z : ℍ) : ℝ≥0∞ :=
  ENNReal.ofReal (z.im^2 *
    (‖((lineDeriv ℝ F (z.re,z.im) (1,0):ℝ):ℂ)‖^2 +
      ‖((lineDeriv ℝ F (z.re,z.im) (0,1):ℝ):ℂ)‖^2))

/-- Exact conformal change of the physical density at a point where the
source cutoff is differentiable and the target is its local image. -/
theorem actual_moebius_openingLineEnergyDensity_eq
    {G F : Plane → ℝ} (A : SL(2,ℝ)) (z : ℍ)
    (hq : DifferentiableAt ℝ G (z.re,z.im))
    (hLoc : F =ᶠ[𝓝 (((A • z).re,(A • z).im):Plane)] G ∘ moebiusPlane A⁻¹) :
    openingLineEnergyDensity F (A • z) = openingLineEnergyDensity G z := by
  let w := A • z
  let q : Plane := (z.re,z.im)
  let p : Plane := (w.re,w.im)
  let g := moebiusPlane A⁻¹
  have he : g p = q := by
    change moebiusPlane A⁻¹ ((A • z).re,(A • z).im) = (z.re,z.im)
    rw [moebiusPlane_actual,inv_smul_smul]
  have hg : DifferentiableAt ℝ g p := (hasFDerivAt_moebiusPlane A⁻¹ w).differentiableAt
  have hG : HasFDerivAt G (fderiv ℝ G q) (g p) := by
    rw [he]
    exact hq.hasFDerivAt
  have hF := (hG.comp p hg.hasFDerivAt).congr_of_eventuallyEq hLoc
  let L := Complex.ofRealCLM.comp (fderiv ℝ G q)
  have hCot := actual_moebius_cotangent_energy A⁻¹ L w
  dsimp only [w] at hCot
  simp only [inv_smul_smul] at hCot
  have hnew (v : Plane) : ((lineDeriv ℝ F p v : ℝ):ℂ) = L (fderiv ℝ g p v) := by
    rw [hF.differentiableAt.lineDeriv_eq_fderiv,hF.fderiv]
    rfl
  have hold (v : Plane) : ((lineDeriv ℝ G q v : ℝ):ℂ) = L v := by
    rw [hq.lineDeriv_eq_fderiv]
    rfl
  change ENNReal.ofReal (w.im^2*
      (‖((lineDeriv ℝ F p (1,0):ℝ):ℂ)‖^2 + ‖((lineDeriv ℝ F p (0,1):ℝ):ℂ)‖^2)) =
    ENNReal.ofReal (z.im^2*
      (‖((lineDeriv ℝ G q (1,0):ℝ):ℂ)‖^2 + ‖((lineDeriv ℝ G q (0,1):ℝ):ℂ)‖^2))
  rw [hnew,hnew,hold,hold]
  exact congrArg ENNReal.ofReal hCot

/-- The true line derivative energy of an invariant locally Lipschitz
lift is itself deck-invariant almost everywhere. -/
theorem opening_line_energy_density_deck_invariant
    (Γ : Subgroup SL(2,ℝ)) (F : Plane → ℝ)
    (hInv : ∀ (γ : Γ) (z : ℍ), F ((γ • z).re,(γ • z).im) = F (z.re,z.im))
    (hDiff : ∀ᵐ p ∂ volume, p ∈ upperPlane → DifferentiableAt ℝ F p)
    (γ : Γ) :
    ∀ᵐ z : ℍ ∂volume, openingLineEnergyDensity F (γ • z) = openingLineEnergyDensity F z := by
  have hUp : IsOpen upperPlane := isOpen_lt continuous_const continuous_snd
  have hAE := upperHalfPlane_ae_of_plane_ae hDiff
  filter_upwards [hAE] with z hz
  let A := (γ : SL(2,ℝ))
  let w := A • z
  have hLoc : F =ᶠ[𝓝 ((w.re,w.im):Plane)] F ∘ moebiusPlane A⁻¹ := by
    filter_upwards [hUp.mem_nhds (show (w.re,w.im) ∈ upperPlane from w.im_pos)] with p hp
    let x : ℍ := ⟨⟨p.1,p.2⟩,hp⟩
    change F (x.re,x.im) = F (moebiusPlane A⁻¹ (x.re,x.im))
    rw [moebiusPlane_actual]
    exact (hInv γ⁻¹ x).symm
  exact actual_moebius_openingLineEnergyDensity_eq A z (hz z.im_pos) hLoc

/-- Exact weak-piece energy under the original Möbius map. It only
needs a.e. differentiability of the source real cutoff on the plane,
so it also applies after the tilewise paste. -/
theorem actual_moebius_line_cutoff_piece_energy
    (G F : Plane → ℝ)
    (hDiff : ∀ᵐ p ∂volume, p ∈ upperPlane → DifferentiableAt ℝ G p)
    (A : SL(2,ℝ)) {Ω : Set Plane} (hΩ : IsOpen Ω)
    (S : Set ℍ) (hS : MeasurableSet S) (hSΩ : ∀ z ∈ S, (z.re,z.im) ∈ Ω)
    (hSame : EqOn (G ∘ moebiusPlane A⁻¹) F (framedOpenSet A Ω)) :
    (∫⁻ z in (fun z : ℍ => A • z) '' S, openingLineEnergyDensity F z) =
      ∫⁻ z in S, openingLineEnergyDensity G z := by
  have hMP : MeasurePreserving (fun z : ℍ => A • z) volume volume :=
    measurePreserving_smul (Matrix.SpecialLinearGroup.mapGL ℝ A) volume
  rw [←hMP.setLIntegral_comp_emb (Homeomorph.smul A).measurableEmbedding]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS,ae_restrict_of_ae (upperHalfPlane_ae_of_plane_ae hDiff)] with z hz hd
  let w := A • z
  let q : Plane := (z.re,z.im)
  let p : Plane := (w.re,w.im)
  let g := moebiusPlane A⁻¹
  have he : g p = q := by
    change moebiusPlane A⁻¹ ((A • z).re,(A • z).im) = (z.re,z.im)
    rw [moebiusPlane_actual,inv_smul_smul]
  have hp : p ∈ framedOpenSet A Ω := by
    refine ⟨w.im_pos,?_⟩
    change g p ∈ Ω
    rw [he]
    exact hSΩ z hz
  have hLoc : F =ᶠ[𝓝 p] G ∘ g :=
    Filter.eventuallyEq_of_mem ((isOpen_framedOpenSet A hΩ).mem_nhds hp) hSame.symm
  exact actual_moebius_openingLineEnergyDensity_eq A z (hd z.im_pos) hLoc

theorem actual_opening_unchanged_lipschitz_tile_energy
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ]
    (φ : OrbitSurface Γ → ℝ) {M : NNReal} (hφ : LipschitzWith M φ)
    (A : SL(2,ℝ)) {Ω : Set Plane} (hΩ : IsOpen Ω)
    (S : Set ℍ) (hS : MeasurableSet S) (hSΩ : ∀ z ∈ S, (z.re,z.im) ∈ Ω)
    (F : Plane → ℝ)
    (hSame : EqOn (originalRealLift Γ φ ∘ moebiusPlane A⁻¹) F (framedOpenSet A Ω)) :
    let G := originalRealLift Γ φ
    actualWeakPieceEnergy ((fun z : ℍ => A • z) '' S)
      (fun p => ((lineDeriv ℝ F p (1,0):ℝ):ℂ))
      (fun p => ((lineDeriv ℝ F p (0,1):ℝ):ℂ)) =
    actualWeakPieceEnergy S
      (fun p => ((lineDeriv ℝ G p (1,0):ℝ):ℂ))
      (fun p => ((lineDeriv ℝ G p (0,1):ℝ):ℂ)) :=
  actual_moebius_line_cutoff_piece_energy _ F (old_opening_plane_lift_ae_differentiableAt Γ hφ)
    A hΩ S hS hSΩ hSame

end WP.V5.CuspOpening
