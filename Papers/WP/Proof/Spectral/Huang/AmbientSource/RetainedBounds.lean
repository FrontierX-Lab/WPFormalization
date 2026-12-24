import Papers.WP.Proof.Spectral.Huang.AmbientSource.Trace
import Papers.WP.Proof.Spectral.Huang.RetainedMassSource.NormalizedMassBasic

/-! OWN well-definedness and unit-mass bounds on the literal normal source
truncation. No carrier-result record or retained-tail hypothesis is needed. -/
noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientRetained
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.AmbientSpectral Set MeasureTheory
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
 {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
 {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)

theorem actual_source_retained_mass_bounds (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (L : ℝ) (Q : ℕ)
    (φ : (A.model g n X).surface.Point→ℂ)
    (hφ : MemLp φ 2 (A.model g n X).surface.area)
    (hunit : (∫p,Complex.normSq (φ p) ∂(A.model g n X).surface.area)=1) :
    Integrable (fun p=>Complex.normSq (φ p)) (A.model g n X).surface.area ∧
      sourceRetainedMass A B W g n hs X L Q φ ∈ Icc 0 1 := by
  exact ⟨RetainedMassSource.normSq_integrable_of_memLp _ φ hφ,
    RetainedMassSource.restricted_unit_mass _ φ
      (truncation A B W g n hs X (DetectorProof.truncationHeight L Q)) hφ hunit⟩

theorem actual_listed_retained_mass_bounds (S : SpectralGeometry H)
    (R : AmbientSpectralRealization A S) (g n : ℕ) (hs : WP.Stable g n)
    (X : G.Moduli g n (fun _=>0)) (L : ℝ) (Q j : ℕ) (ell : ℝ)
    (hj : S.positiveEigenvalue X j=some ell) :
    Integrable (fun p=>Complex.normSq (R.eigenfunction g n X j p))
      (A.model g n X).surface.area ∧ retainedMass A B W R g n hs X L Q j ∈ Icc 0 1 := by
  have heig:=R.equation g n X j ell hj
  have hn:=R.orthonormal g n X j j ell ell hj hj
  simp only [ite_true] at hn
  rw [RetainedMassSource.integral_inner_self_eq_normSq] at hn
  have hu : (∫p,Complex.normSq (R.eigenfunction g n X j p)
      ∂(A.model g n X).surface.area)=1 := by exact_mod_cast hn
  exact actual_source_retained_mass_bounds A B W g n hs X L Q _ heig.1 hu

end WP.V5.AmbientRetained
