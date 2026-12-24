import Papers.WP.Proof.Local.AreaRootedClasses.WPBind
import Papers.WP.Proof.Local.AreaRootedClasses.AreaLaw
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete

/-! The original finite surface in the Brownian-plane statement, with
the exact cusp index and the conditional full-area root in the original WP
mixture. This uses the existing complete-source geometry. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u v w
open scoped ENNReal
namespace WP.V5.Brownian.BC.FiniteWPAreaLaw

open Set MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.Statements
open WP.V5.Local.AreaRootedClasses WP.V5.MeasuredGeometry WP.V5.Stage1.NativeQuotient

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}

/-- On the actual full surface with n+1 cusps, the original conditional
point has probability density exactly dA divided by 2π(n−1).
The WP mixture keeps precisely this original normalized point sample. -/
theorem original_wp_sphere_area_root_law (B : SourceBundle A hc) {n : ℕ} (hn : 2 ≤ n) :
    let C := quotientClassicalGeometry
    let hs : WP.Stable 0 (n+1) := by unfold WP.Stable; omega
    let An := ENNReal.ofReal (2*Real.pi*((n:ℝ)-1))
    let Γ := B.group 0 (n+1) hs
    (∀ X, area (Γ X) univ = An ∧ areaRootLaw (Γ X) = An⁻¹ • area (Γ X) ∧
      IsProbabilityMeasure (areaRootLaw (Γ X))) ∧
    wpGHPLaw C B 0 (n+1) hs =
      (wpProbability G 0 (n+1)).bind (fun X =>
        (An⁻¹ • area (Γ X)).map (fun p => toProperGHP (quotientPointedAt C (Γ X) p))) := by
  intro C hs An Γ
  have hArea (X : G.Moduli 0 (n+1) (fun _ => 0)) : area (Γ X) univ = An := by
    dsimp only [Γ,An]
    rw [B.actualArea 0 (n+1) hs X]
    congr 1
    push_cast
    ring
  have hRoot (X : G.Moduli 0 (n+1) (fun _ => 0)) : areaRootLaw (Γ X) = An⁻¹ • area (Γ X) := by
    unfold areaRootLaw
    rw [hArea X]
  refine ⟨fun X => ⟨hArea X,hRoot X, areaRootLaw_isProbability (B.cofiniteGroup 0 (n+1) hs X)⟩,?_⟩
  rw [wpGHPLaw_eq_bind]
  congr 1
  funext X
  have he := surfaceGHPLaw_eq_areaRoot C (B.cofiniteGroup 0 (n+1) hs X)
  change surfaceGHPLaw C (B.cofiniteGroup 0 (n+1) hs X) =
    (areaRootLaw (Γ X)).map (fun p => toProperGHP (quotientPointedAt C (Γ X) p)) at he
  rwa [hRoot X] at he

end WP.V5.Brownian.BC.FiniteWPAreaLaw
