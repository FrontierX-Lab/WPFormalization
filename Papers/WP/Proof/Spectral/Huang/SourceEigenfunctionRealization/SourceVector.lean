import Papers.WP.Proof.Spectral.Huang.SourceEigenfunctionRealization.SourcePullback
import Papers.WP.Proof.Spectral.WeilPetersson.SourceSpectralAdapters

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.SourceEigenfunctionRealization
open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Joint
open WP.V5.Task2.CriticalMoving.Wrappers
open WP.Geometry.HyperbolicModel
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology

lemma toLp_ne_zero_of_self_integral_one {Ω:Type*}[MeasurableSpace Ω]
    (μ:Measure Ω)(f:Ω→ℂ)(hf:MemLp f 2 μ)(hself:(∫p,star (f p)*f p ∂μ)=1) :
    hf.toLp f≠0 := by
  intro hz
  have he:=hf.coeFn_toLp
  rw [hz] at he
  have hzero:f=ᵐ[μ]fun p=>0:=he.symm.trans (Lp.coeFn_zero ℂ 2 μ)
  have hi:(∫p,star (f p)*f p ∂μ)=0:=by
    calc
      _ = ∫p,(0:ℂ) ∂μ:=integral_congr_ae (hzero.mono fun p hp=>by rw [hp,star_zero,zero_mul])
      _ = 0:=integral_zero _ _
  exact zero_ne_one (hi.symm.trans hself)

/-- Every listed source eigenfunction is pulled to the SAME literal SL quotient,
with C2 PDE, whole physical L2, zero mean, unit square integral and nonzero L2
class proved internally. Smooth regularity and closed-domain inclusion are
separate, so this statement assumes neither the desired actual eigenvalue nor
a gap/count/limit comparison. -/
theorem listed_source_eigenfunction_actual_data {P:WP.PsiTheory}
    {G:WeilPeterssonGeometry.{u,v} P}{H:HyperbolicCurveGeometry.{u,v,w} G}
    (A:HuangCarrierGeometry G H)(B:SourceBundle A.ambient A.complete_domain)
    (W:ClassicalWPSource B)(S:SpectralGeometry H)(RH:HuangSpectralRealization G H A S)
    (g n:ℕ)(hs:WP.Stable g n)(X:G.Moduli g n (fun _=>0))(j:ℕ)(ell:ℝ)
    (he:S.positiveEigenvalue X j=some ell) :
    let l:=sourceLift W g n hs X
    let φ:=RH.eigenfunction g n X j
    let f:=actualRepresentative (A.ambient.model g n X).surface (A.complete_domain g n X)
      (B.regularity g n hs X) l φ
    ∃hf:MemLp f 2 (ActualPDE.surfaceArea l.group),
      ContDiffOn ℝ (2:ℕ∞) (ActualPDE.zeroExtendedLift l.group f) ActualPDE.upperHalfPlaneSet ∧
      (∀z:ℍ,ActualPDE.positiveHyperbolicExpression l.group f z=
        (ell:ℂ)*f (OrbitSurface.projection l.group z)) ∧
      (∫p,f p ∂ActualPDE.surfaceArea l.group)=0 ∧
      (∫p,star (f p)*f p ∂ActualPDE.surfaceArea l.group)=1 ∧ hf.toLp f≠0 := by
  dsimp only
  let Q:=(A.ambient.model g n X).surface
  let l:=sourceLift W g n hs X
  let φ:=RH.eigenfunction g n X j
  let f:=actualRepresentative Q (A.complete_domain g n X) (B.regularity g n hs X) l φ
  have hp:=source_eigenfunction_actual_c2 Q (A.complete_domain g n X) (B.regularity g n hs X)
    l (B.geometry g n hs X) (B.areaCompatibility g n hs X) ell φ (RH.equation g n X j ell he)
  obtain ⟨hf,hc2,hpde⟩:=hp
  have hzero:(∫p,f p ∂ActualPDE.surfaceArea l.group)=0:=
    (integral_actualRepresentative Q (A.complete_domain g n X) (B.regularity g n hs X)
      l (B.geometry g n hs X) (B.areaCompatibility g n hs X) φ).trans
      (RH.constant_orthogonal g n X j ell he)
  have hself:(∫p,star (f p)*f p ∂ActualPDE.surfaceArea l.group)=1:=by
    rw [integral_actualRepresentative_square Q (A.complete_domain g n X) (B.regularity g n hs X)
      l (B.geometry g n hs X) (B.areaCompatibility g n hs X) φ]
    exact (RH.orthonormal g n X j j ell ell he he).trans (ite_eq_left rfl)
  exact ⟨hf,hc2,hpde,hzero,hself,toLp_ne_zero_of_self_integral_one _ f hf hself⟩

end WP.V5.Spectral.SourceEigenfunctionRealization
