import Papers.WP.Proof.Spectral.NormalWeakH1RealForm.WeakSpace

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Finset
namespace WP.V5.Spectral.WeakRealForm
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal WP.V5.Spectral.NetLowCount
open WP.V5.Spectral.NormalWeakH1 WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The mass basis and all gradient synthesis are internally constructed
on the ORIGINAL raw-function space. No orthogonal-basis or count field. -/
theorem bounded_geometry_weak_subspace_bound
    (K eps : ℝ) (hK : 0 ≤ K) (heps : 0 < eps) :
    ∃ C s0 : ℝ, 0 < C ∧ 0 < s0 ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X),
        (∀ i z, letI := G.charts
          z∈(G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) →
        (letI := G.charts; ENNReal.ofReal eps < globalInjectivityRadius G.weight) →
        ∀ (T : Submodule ℝ (X→ℝ)) [FiniteDimensional ℝ T]
          (Dx Dy : T→ₗ[ℝ](ℕ→Plane→ℝ))
          (_hw : ∀ v : T, HasWeakH1Gradient X G.toConformalRealization v.val (Dx v) (Dy v)),
          (∀ v : T, v.val=ᵐ[X.measure]0 → v=0) →
          ∀ s∈Ioc (0:ℝ) s0,
            (∀ v : T, weakEnergy X G.toConformalRealization (Dx v) (Dy v) ≤
              s*(∫ x, (v.val x)^2 ∂X.measure)) →
            ((Module.finrank ℝ T-1:ℕ):ℝ) ≤ C*(X.measure univ).toReal*Real.sqrt s := by
  classical
  obtain ⟨C,s0,hC,hs0,hB⟩ := bounded_geometry_weak_low_family_bound K eps hK heps
  refine ⟨C,s0,hC,hs0,?_⟩
  intro X _ _ G hcurv hinj T _ Dx Dy hw hDetect s hs hlow
  let hM := fun v : T=>(hw v).1
  let hx := fun v : T=>(hw v).2.1
  let hy := fun v : T=>(hw v).2.2.1
  obtain ⟨b,hOrth⟩ := exists_mass_orthonormal_basis X.measure T hM hDetect
  let J := massMap X.measure T hM
  let D := gradientMap X G.toConformalRealization Dx Dy hx hy
  have hO : Orthonormal ℝ (fun i=>weakMassColumn X G.toConformalRealization
      (b i).val (Dx (b i)) (Dy (b i)) (hw (b i))) := hOrth
  have hR (c : EuclideanSpace ℝ (Fin (Module.finrank ℝ T))) :
      ‖finiteSynthesis (fun i=>weakGradientColumn X G.toConformalRealization
        (b i).val (Dx (b i)) (Dy (b i)) (hw (b i))) c‖^2 ≤
      s*‖finiteSynthesis (fun i=>weakMassColumn X G.toConformalRealization
        (b i).val (Dx (b i)) (Dy (b i)) (hw (b i))) c‖^2 := by
    change ‖finiteSynthesis (fun i=>D (b i)) c‖^2 ≤ s*‖finiteSynthesis (fun i=>J (b i)) c‖^2
    rw [←linearMap_synthesis D b c,←linearMap_synthesis J b c]
    rw [norm_gradientMap_sq,norm_massMap_sq]
    exact hlow _
  have hh := hB X G hcurv hinj (fun i=>(b i).val) (fun i=>Dx (b i)) (fun i=>Dy (b i))
    (fun i=>hw (b i)) hO s hs hR
  simpa only [Fintype.card_fin] using hh

/-- Exact complex multiplicity is preserved by the ACTUAL real form.
The normal source must still prove its conjugation stability and SAME
weak-energy transport; those paper obligations are visible, not hidden. -/
theorem bounded_geometry_complex_real_form_bound
    (K eps : ℝ) (hK : 0 ≤ K) (heps : 0 < eps) :
    ∃ C s0 : ℝ, 0 < C ∧ 0 < s0 ∧
      ∀ (X : ProperPointedMeasured) [CompactSpace X] [ConnectedSpace X]
        (G : SmoothRealization X),
        (∀ i z, letI := G.charts
          z∈(G.atlas.chart i).target → |localCurvature G.weight i z| ≤ K) →
        (letI := G.charts; ENNReal.ofReal eps < globalInjectivityRadius G.weight) →
        ∀ (S : Submodule ℂ (X→ℂ)) [FiniteDimensional ℂ S],
          (∀ f : S, (fun x=>star (f.val x))∈S) →
          ∀ (Dx Dy : realPartSpace S→ₗ[ℝ](ℕ→Plane→ℝ))
            (_hw : ∀ v : realPartSpace S,
              HasWeakH1Gradient X G.toConformalRealization v.val (Dx v) (Dy v)),
            (∀ v : realPartSpace S, v.val=ᵐ[X.measure]0 → v=0) →
            ∀ s∈Ioc (0:ℝ) s0,
              (∀ v : realPartSpace S, weakEnergy X G.toConformalRealization (Dx v) (Dy v) ≤
                s*(∫ x, (v.val x)^2 ∂X.measure)) →
              ((Module.finrank ℂ S-1:ℕ):ℝ) ≤ C*(X.measure univ).toReal*Real.sqrt s := by
  obtain ⟨C,s0,hC,hs0,hB⟩ := bounded_geometry_weak_subspace_bound K eps hK heps
  refine ⟨C,s0,hC,hs0,?_⟩
  intro X _ _ G hcurv hinj S _ hConj Dx Dy hw hDetect s hs hlow
  let : FiniteDimensional ℝ (realPartSpace S) := (reLinear S).finiteDimensional_range
  have hh := hB X G hcurv hinj (realPartSpace S) Dx Dy hw hDetect s hs hlow
  rwa [real_form_finrank S hConj] at hh

end WP.V5.Spectral.WeakRealForm
