import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.SourceRetainedObjects
import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.NormalizedMassBasic
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeTruncatedDiagonal
import Papers.WP.Proof.Spectral.Huang.AmbientSource.Trace
import Papers.WP.Proof.Spectral.Huang.SourceEigenfunctionRealization.SourcePullback
import Papers.WP.Proof.Spectral.Funnel.Energy.CuspBoundaryMass

/-! The actual retained-mass inequality of Huang, Lemma 6.5 and (6.21)–(6.24).
The zero Fourier mode is retained, so the argument applies to residual as well
as cuspidal eigenfunctions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.Spectral.RetainedMassSource

open WP WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Spectral.UniformCusps WP.V5.Stage1.CoherentLift
open WP.V5.Spectral.SourceEigenfunctionRealization WP.V5.Spectral.FunnelModes
open WP.V5.AmbientSpectral WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open Set MeasureTheory Real
open scoped UpperHalfPlane MatrixGroups

section Native

variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Sum the mode decay over the actual disjoint labeled tails. At the initial
height their total mass is bounded by the whole physical norm square. -/
theorem source_native_cusp_tail_le_total_c2
    (u : ActualPDE.Surface C.lift.group → ℂ)
    (k : ℝ) (hk : 0 < k) (hu : IsC2EigenSection C.lift.group (1/4-k^2) u)
    (Y : ℝ) (hY : 1 ≤ Y) (d : ℝ) (hd : 0 ≤ d) :
    (∫ p in (retainedSourceCuspLocus C (Y*exp d))ᶜ,
      Complex.normSq (u p) ∂OrbitSurface.area C.lift.group) ≤
      exp (-2*k*d) * ∫ p, Complex.normSq (u p) ∂OrbitSurface.area C.lift.group := by
  let Z := Y*exp d
  have hPos : 0 < Y := zero_lt_one.trans_le hY
  have hZ : 1 ≤ Z := hY.trans (le_mul_of_one_le_right hPos.le (one_le_exp hd))
  let T (h : ℝ) (j : Fin C.atlas.count) :=
    OrbitSurface.projection C.lift.group ''
      ((fun z : ℍ => C.atlas.scaling j • z) '' {z : ℍ | h < z.im})
  let m (p : ActualPDE.Surface C.lift.group) := Complex.normSq (u p)
  let μ := OrbitSurface.area C.lift.group
  have hInt : Integrable m μ := normSq_integrable_of_memLp μ u hu.1.2
  have hMeas (h : ℝ) (j : Fin C.atlas.count) : MeasurableSet (T h j) :=
    ((OrbitSurface.isOpenQuotientMap_projection C.lift.group).isOpenMap _
      ((Homeomorph.smul (C.atlas.scaling j) : ℍ ≃ₜ ℍ).isOpenMap _
        (isOpen_lt continuous_const UpperHalfPlane.continuous_im))).measurableSet
  have hSum (h : ℝ) (hh : 1 ≤ h) :
      (∫ p in ⋃ j, T h j, m p ∂μ) = ∑ j, ∫ p in T h j, m p ∂μ :=
    integral_iUnion_fintype (hMeas h) (source_cusp_height_disjoint C h hh)
      (fun _ => hInt.integrableOn)
  have hCusp (j : Fin C.atlas.count) :
      (∫ p in T Z j, m p ∂μ) ≤ exp (-2*k*d) * ∫ p in T Y j, m p ∂μ := by
    have h := actual_cusp_tail_mass_decay_c2 C.lift.group u (C.atlas.scaling j) Y hPos
      (C.atlas.generator j) (generator_signed_frame C j) k hk hu
      (source_cusp_period_injective C j Y hY) d hd
    rw [source_cusp_period_image_at_height C j Z, source_cusp_period_image_at_height C j Y] at h
    simpa only [T, m, μ, Complex.normSq_eq_norm_sq] using h
  simp only [retainedSourceCuspLocus, compl_compl]
  change (∫ p in ⋃ j, T Z j, m p ∂μ) ≤ exp (-2*k*d) * ∫ p, m p ∂μ
  rw [hSum Z hZ]
  calc
    _ ≤ ∑ j, exp (-2*k*d) * ∫ p in T Y j, m p ∂μ :=
      Finset.sum_le_sum fun j _ => hCusp j
    _ = exp (-2*k*d) * ∫ p in ⋃ j, T Y j, m p ∂μ := by
      rw [hSum Y hY, Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hInt (ae_of_all _ (fun p => Complex.normSq_nonneg (u p))))
      (exp_pos _).le

/-- Sum the mode decay over the actual disjoint labeled tails. At the initial
height their total mass is bounded by the whole physical norm square. -/
theorem source_native_cusp_tail_le_total
    (u : ActualPDE.Surface C.lift.group → ℂ)
    (k : ℝ) (hk : 0 < k) (hu : ActualPDE.IsEigenSection C.lift.group (1/4-k^2) u)
    (Y : ℝ) (hY : 1 ≤ Y) (d : ℝ) (hd : 0 ≤ d) :
    (∫ p in (retainedSourceCuspLocus C (Y*exp d))ᶜ,
      Complex.normSq (u p) ∂OrbitSurface.area C.lift.group) ≤
      exp (-2*k*d) * ∫ p, Complex.normSq (u p) ∂OrbitSurface.area C.lift.group :=
  source_native_cusp_tail_le_total_c2 C u k hk (isC2EigenSection_of_smooth C.lift.group hu) Y hY d hd

end Native

set_option linter.unusedVariables false in
/-- Sharp upper bound for the lost mass of every normalized actual source
eigenfunction below the given subquarter threshold, at the original cutoff. -/
theorem ambient_normalized_eigenfunction_retained_tail {P:PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H) {hc:CompleteAmbient A}
    (B:SourceBundle A hc)(W:ClassicalWPSource B)
    (g n:ℕ)(hs:WP.Stable g n)(hn:1 ≤ n)(X:G.Moduli g n (fun _=>0))
    (L ε ell:ℝ)(Q:ℕ)(hL:1 ≤ L)(hQ:1 ≤ Q)(hε:0 < ε)
    (φ:(A.model g n X).surface.Point→ℂ)
    (heig:HyperbolicL2Eigenfunction (A.model g n X).surface φ ell)
    (hell0:0 < ell)(hell:ell ≤ 1/4-ε)
    (hunit:(∫p,Complex.normSq (φ p) ∂(A.model g n X).surface.area)=1) :
    1-WP.V5.AmbientSpectral.sourceRetainedMass A B W g n hs X L Q φ ≤ exp (-(2*sqrt ε*L)*(Q:ℝ)) := by
  let T := (A.model g n X).surface
  let C := (W.typeData g n hs).sourceCusps X
  let l := C.lift
  let hDomain := hc g n X
  let := C.discrete
  let := C.free
  let e := sourceIsometry T hDomain l
  let f := actualRepresentative T hDomain (B.regularity g n hs X) l φ
  let k := sqrt (1/4-ell)
  let d := L*(Q:ℝ)
  let Y := DetectorProof.truncationHeight L Q
  have hQpos : (0:ℝ) < Q := by exact_mod_cast (Nat.zero_lt_of_lt hQ)
  have hd : 0 ≤ d := (mul_pos (zero_lt_one.trans_le hL) hQpos).le
  have hY : 1 ≤ Y :=
    (by norm_num : (1:ℝ) ≤ 3).trans (le_mul_of_one_le_right (by norm_num) (one_le_exp hd))
  have hk' : ε ≤ 1/4-ell := by linarith
  have hk : 0 < k := sqrt_pos_of_pos (hε.trans_le hk')
  have he : 1/4-k^2 = ell := by
    change 1/4-(sqrt (1/4-ell))^2 = ell
    rw [sq_sqrt (hε.le.trans hk')]
    ring
  obtain ⟨hfMem,hfC2,hfPDE⟩ := source_eigenfunction_actual_c2 T hDomain
    (B.regularity g n hs X) l (B.geometry g n hs X) (B.areaCompatibility g n hs X) ell φ heig
  have hf : IsC2EigenSection l.group ell f := ⟨⟨hfC2,hfMem⟩,hfPDE⟩
  have hfIsom : f = φ ∘ e := by
    funext x
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective l.group x
    calc
      f (OrbitSurface.projection l.group z) = φ (T.project z) :=
        actualRepresentative_project T hDomain (B.regularity g n hs X) l φ z
      _ = (φ ∘ e) (OrbitSurface.projection l.group z) :=
        congrArg φ (sourceIsometry_projection T hDomain l z).symm
  have hMP := sourceIsometry_area T hDomain l
  have hNativeUnit :
      (∫ p, Complex.normSq (f p) ∂OrbitSurface.area l.group) = 1 := by
    rw [hfIsom]
    exact (hMP.integral_comp e.toHomeomorph.measurableEmbedding
      (fun p => Complex.normSq (φ p))).trans hunit
  have hSpectral : IsC2EigenSection l.group (1/4-k^2) f := by
    rw [he]
    exact hf
  have hTail := source_native_cusp_tail_le_total_c2 C f k hk hSpectral
    3 (by norm_num) d hd
  rw [hNativeUnit,mul_one] at hTail
  let E := sourceCutoffSet A B W g n hs X Y
  have hE : MeasurableSet E := (source_cutoff_area A B W g n hs X Y hY).1
  have hIdent : e ⁻¹' E = retainedSourceCuspLocus C Y :=
    source_truncation_preimage_retained A B W g n hs X Y
  have hTransport :
      (∫ p in (retainedSourceCuspLocus C Y)ᶜ, Complex.normSq (f p)
        ∂OrbitSurface.area l.group) =
      ∫ p in Eᶜ, Complex.normSq (φ p) ∂T.area := by
    rw [hfIsom, ← hIdent, ← preimage_compl]
    exact hMP.setIntegral_preimage_emb e.toHomeomorph.measurableEmbedding
      (fun p : T.Point => Complex.normSq (φ p)) Eᶜ
  have hSplit := integral_add_compl hE (normSq_integrable_of_memLp T.area φ heig.1)
  rw [hunit] at hSplit
  have hLost : 1 - WP.V5.AmbientSpectral.sourceRetainedMass A B W g n hs X L Q φ =
      ∫ p in Eᶜ, Complex.normSq (φ p) ∂T.area := by
    change 1 - (∫ p in E, Complex.normSq (φ p) ∂T.area) = _
    linarith only [hSplit]
  rw [hLost, ← hTransport]
  calc
    _ ≤ exp (-2*k*d) := hTail
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have hK : sqrt ε ≤ k := sqrt_le_sqrt hk'
      have hm := mul_le_mul_of_nonneg_right hK hd
      dsimp only [d] at hm ⊢
      nlinarith only [hm]

/-- Sharp upper bound for the lost mass of every normalized actual source
eigenfunction below the given subquarter threshold, at the original cutoff. -/
theorem normalized_eigenfunction_retained_tail {P:PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:HuangCarrierGeometry G H)
    (B:WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)(W:ClassicalWPSource B)
    (g n:ℕ)(hs:WP.Stable g n)(hn:1 ≤ n)(X:G.Moduli g n (fun _=>0))
    (L ε ell:ℝ)(Q:ℕ)(hL:1 ≤ L)(hQ:1 ≤ Q)(hε:0 < ε)
    (φ:(A.ambient.model g n X).surface.Point→ℂ)
    (heig:HyperbolicL2Eigenfunction (A.ambient.model g n X).surface φ ell)
    (hell0:0 < ell)(hell:ell ≤ 1/4-ε)
    (hunit:(∫p,Complex.normSq (φ p) ∂(A.ambient.model g n X).surface.area)=1) :
    1-sourceRetainedMass A B W g n hs X L Q φ ≤ exp (-(2*sqrt ε*L)*(Q:ℝ)) :=
  ambient_normalized_eigenfunction_retained_tail A.ambient B W g n hs hn X L ε ell Q
    hL hQ hε φ heig hell0 hell hunit

end WP.V5.Spectral.RetainedMassSource
