import Papers.WP.Proof.HigherOrder.V5GaussianLatticeNormalization

set_option maxHeartbeats 3600000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter MeasureTheory WP.Analysis
open WP.V5.Task2.HigherOrder.Remaining2 WP.V5.Task2.HigherOrder.Remaining3
open scoped Topology

lemma gaussian_source_leading_factor (p g : ℕ) (Ω U : Set ℂ) (S Bc Yc : ℂ → ℂ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (Y : ℝ) (hY : Y ∈ Ico (0:ℝ) y₀) :
    (markedModel g p 0/Real.pi:ℂ)*Complex.exp ((complexity g p:ℂ)*S (XR Y))*Bc (XR Y)=
      (markedModel g p Y/Real.pi:ℂ) := by
  have hx : XR Y ∈ Ico (0:ℝ) xCritical :=
    ⟨XR_nonneg_interior Y hY,XR_strictMonoOn hY.2.le (by simp) hY.2⟩
  have hp := hsource.2.2.2.2.2.2.2.2.2.2.2.2 (XR Y) hx
  have he := congrArg Complex.ofReal (extraction_factorization_proof g p Y hY)
  push_cast at he
  rw [hp.1,hp.2.1]
  calc _ = ((markedModel g p 0:ℂ)*Complex.exp ((complexity g p:ℂ)*(extractionS (XR Y):ℂ))*
          (extractionB p (XR Y):ℂ))/(Real.pi:ℂ) := by ring
       _ = _ := by rw [←he]

lemma gaussian_actual_source_integrand_identity (p g : ℕ) (Ω U : Set ℂ)
    (L : ℕ → ℂ → ℂ) (S Bc Yc : ℂ → ℂ) (ν κ : ℝ)
    (hsource : OrdinaryMarkedSourceGerms p Ω U S Bc Yc)
    (D : GaussianOrdinaryData p Ω U S Bc Yc ν) (Y : ℝ)
    (hY : Y ∈ Ico (densityY ν) y₀) (hY0 : 0 ≤ Y)
    (u : ℂ) (hu : ‖u‖ < 4*D.radius) :
    let h : ℝ := complexity g p
    let J := ⌊κ*h⌋₊
    let z := (XR Y:ℂ)*Complex.exp (Complex.I*u*D.invSqrtVariance Y)
    Complex.exp (-Complex.I*(h:ℂ)*(Psi (XR Y):ℂ)*u*D.invSqrtVariance Y)*
      sourceFiniteModel g p L S Bc Yc κ z=
      (markedModel g p Y/Real.pi:ℂ)*gaussianFiniteSourceIntegrand L D h J Y u := by
  dsimp only
  let h : ℝ := complexity g p
  let J : ℕ := ⌊κ*h⌋₊
  let z : ℂ := (XR Y:ℂ)*Complex.exp (Complex.I*u*D.invSqrtVariance Y)
  have htrace := (D.interior_trace Y hY).2.2.2 u hu
  have hBn : Bc (XR Y:ℂ) ≠ 0 := by
    have hx : XR Y ∈ Ico (0:ℝ) xCritical :=
      ⟨XR_nonneg_interior Y ⟨hY0,hY.2⟩,XR_strictMonoOn hY.2.le (by simp) hY.2⟩
    exact (hsource.2.2.2.2.2.2.2.2.2.2.2.1 _ (hsource.2.2.2.1 _ hx)).2.2
  have hamp : gaussianFinitePremorseAmplitude L D h J Y u=
      Bc z/Bc (XR Y)*finiteMarkedFactor L h J (Yc z) := by
    unfold gaussianFinitePremorseAmplitude finiteMarkedFactor
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    dsimp only [gaussianPremorseAmplitude]
    rw [htrace.2.2.2,htrace.2.1]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  have hlead := gaussian_source_leading_factor p g Ω U S Bc Yc hsource Y ⟨hY0,hY.2⟩
  have hphase : Complex.exp ((h:ℂ)*D.phase (Y,u))=
      Complex.exp (-Complex.I*(h:ℂ)*(Psi (XR Y):ℂ)*u*D.invSqrtVariance Y)*
        Complex.exp ((h:ℂ)*S z)/Complex.exp ((h:ℂ)*S (XR Y)) := by
    have hmu : D.scaledMean Y=(Psi (XR Y):ℂ)*D.invSqrtVariance Y := by
      rw [(D.interior_trace Y hY).2.1,(D.interior_trace Y hY).1]
      ring
    rw [htrace.2.2.1,hmu,mul_div_assoc,←Complex.exp_sub,←Complex.exp_add]
    congr 1
    ring
  dsimp only [sourceFiniteModel,gaussianFiniteSourceIntegrand]
  rw [hamp,hphase,←hlead]
  have he : Complex.exp ((h:ℂ)*S (XR Y)) ≠ 0 := Complex.exp_ne_zero _
  dsimp only [h,J,z] at *
  push_cast at *
  field_simp [hBn,he]

end WP.HigherOrder.V5
