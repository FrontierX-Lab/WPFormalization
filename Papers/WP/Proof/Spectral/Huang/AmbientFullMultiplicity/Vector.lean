import Papers.WP.Proof.Spectral.Huang.AmbientSource.Realization
import Papers.WP.Proof.Spectral.Huang.SourceEigenfunctionRealization.ListedActual

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.AmbientMultiplicity
open WP.V5.Spectral WP.V5.AmbientSpectral WP.V5.Spectral.SourceEigenfunctionRealization
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Wrappers WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
/-- Every listed source eigenfunction is pulled to the SAME literal SL quotient,
with C2 PDE, whole physical L2, zero mean, unit square integral and nonzero L2
class proved internally. Smooth regularity and closed-domain inclusion are
separate, so this statement assumes neither the desired actual eigenvalue nor
a gap/count/limit comparison. -/
theorem listed_source_eigenfunction_actual_data {P:WP.PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:AmbientRealization H) {hc:CompleteAmbient A}(B:SourceBundle A hc)
    (W:ClassicalWPSource B)(S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
    (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))(j:ℕ)(ell:ℝ)
    (he:S.positiveEigenvalue X j=some ell) :
    let l:=sourceLift W g n hs X
    let φ:=RH.eigenfunction g n X j
    let f:=actualRepresentative (A.model g n X).surface (hc g n X)
      (B.regularity g n hs X) l φ
    ∃hf:MemLp f 2 (ActualPDE.surfaceArea l.group),
      ContDiffOn ℝ (2:ℕ∞) (ActualPDE.zeroExtendedLift l.group f) ActualPDE.upperHalfPlaneSet ∧
      (∀z:ℍ,ActualPDE.positiveHyperbolicExpression l.group f z=
        (ell:ℂ)*f (OrbitSurface.projection l.group z)) ∧
      (∫p,f p ∂ActualPDE.surfaceArea l.group)=0 ∧
      (∫p,star (f p)*f p ∂ActualPDE.surfaceArea l.group)=1 ∧ hf.toLp f≠0 := by
  dsimp only
  let Q:=(A.model g n X).surface
  let l:=sourceLift W g n hs X
  let φ:=RH.eigenfunction g n X j
  let f:=actualRepresentative Q (hc g n X) (B.regularity g n hs X) l φ
  have hp:=source_eigenfunction_actual_c2 Q (hc g n X) (B.regularity g n hs X)
    l (B.geometry g n hs X) (B.areaCompatibility g n hs X) ell φ (RH.equation g n X j ell he)
  obtain ⟨hf,hc2,hpde⟩:=hp
  have hzero:(∫p,f p ∂ActualPDE.surfaceArea l.group)=0:=
    (integral_actualRepresentative Q (hc g n X) (B.regularity g n hs X)
      l (B.geometry g n hs X) (B.areaCompatibility g n hs X) φ).trans
      (RH.constant_orthogonal g n X j ell he)
  have hself:(∫p,star (f p)*f p ∂ActualPDE.surfaceArea l.group)=1:=by
    rw [integral_actualRepresentative_square Q (hc g n X) (B.regularity g n hs X)
      l (B.geometry g n hs X) (B.areaCompatibility g n hs X) φ]
    exact (RH.orthonormal g n X j j ell ell he he).trans (ite_eq_left rfl)
  exact ⟨hf,hc2,hpde,hzero,hself,toLp_ne_zero_of_self_integral_one _ f hf hself⟩


variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}
  (A:AmbientRealization H) {hc:CompleteAmbient A}(B:SourceBundle A hc)
  (W:ClassicalWPSource B)(S:SpectralGeometry H)(RH:AmbientSpectralRealization A S)
include RH

/-- The ordinary local C2-to-C-infinity theorem is applied to the genuine
inverse source pullback. Whole area, L2 normalization, zero mean and the
nonzero actual vector are internally supplied from the SAME source eigenstate. -/
theorem listed_source_eigenfunction_actual_section
    (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))(j:ℕ)(ell:ℝ)
    (he:S.positiveEigenvalue X j=some ell) :
    let l:=sourceLift W g n hs X
    let f:=actualRepresentative (A.model g n X).surface (hc g n X)
      (B.regularity g n hs X) l (RH.eigenfunction g n X j)
    ∃hf:ActualPDE.IsEigenSection l.group ell f,
      (∫p,f p ∂ActualPDE.surfaceArea l.group)=0 ∧
      (∫p,star (f p)*f p ∂ActualPDE.surfaceArea l.group)=1 ∧ hf.1.2.toLp f≠0 := by
  dsimp only
  obtain ⟨hf,hc2,hpde,hm,hn,hne⟩:=listed_source_eigenfunction_actual_data A B W S RH g n hs X j ell he
  have hcSmooth:=WP.V5.Stage1.C2EigenfunctionProposal.actual_c2_eigenfunction_local_smoothness
    (sourceLift W g n hs X).group ell _ hc2 hpde
  exact ⟨⟨⟨hcSmooth,hf⟩,hpde⟩,hm,hn,hne⟩


end WP.V5.AmbientMultiplicity
