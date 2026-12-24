import Papers.WP.Proof.External.Classical.HuangAmbientTraceScopes
import Papers.WP.Proof.Spectral.Huang.AmbientSource.RetainedBounds

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientTransfer
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.AmbientSpectral Set MeasureTheory Real
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
 {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
 {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
 (S : SpectralGeometry H) (R : AmbientSpectralRealization A S)

theorem enumerated_retained_mass (g n : ℕ) (hs : WP.Stable g n) (hn : 1≤n)
    (Q : ℕ) (hQ : 1≤Q) (X : G.Moduli g n (fun _=>0)) (L ε ell : ℝ)
    (hL : 1≤L) (hε : 0<ε) (j : ℕ)
    (hj : S.positiveEigenvalue X j=some ell) (hell : ell≤1/4-ε) :
    0≤WP.V5.AmbientSpectral.retainedMass A B W R g n hs X L Q j ∧
      WP.V5.AmbientSpectral.retainedMass A B W R g n hs X L Q j≤1 ∧
      1-WP.V5.AmbientSpectral.retainedMass A B W R g n hs X L Q j≤
        exp (-(2*sqrt ε*L)*(Q:ℝ)) := by
  have hm:=WP.V5.AmbientRetained.actual_listed_retained_mass_bounds A B W S R g n hs X L Q j ell hj
  have hu:=R.orthonormal g n X j j ell ell hj hj
  simp only [ite_true] at hu
  rw [RetainedMassSource.integral_inner_self_eq_normSq] at hu
  have hunit:(∫p,Complex.normSq (R.eigenfunction g n X j p) ∂(A.model g n X).surface.area)=1 := by
    exact_mod_cast hu
  have ht:=WP.V5.AmbientSpectral.Classical.normalized_retained_tail G H A B W
    g n hs hn X L ε ell Q hL hQ hε (R.eigenfunction g n X j)
    (R.equation g n X j ell hj) (S.positive X j ell hj) hell hunit
  exact ⟨hm.2.1,hm.2.2,ht⟩

end WP.V5.AmbientTransfer
