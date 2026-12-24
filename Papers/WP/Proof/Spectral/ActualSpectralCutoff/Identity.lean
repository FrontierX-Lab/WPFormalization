import Papers.WP.Proof.External.ActualSelbergHeat

/-! OWN actual-PDE consumers of the exact classical heat input and the
already proved physical orbital cutoff/packing bounds. The approved classic
is kept separate; no global phase/count or WP limit is imported. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.RegularizedHeat.SpectralCutoff
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.Task2.CoefficientsWindows
open WP.V5.Stage1.OrbitalGaussian WP.V5.Stage1.RegularizedHeat
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.Classical

/-- All objects are the SAME computed actual spectral/geometric ones. Tail
summability is produced by the proved physical packing theorem. -/
theorem actual_spectral_cutoff_identity
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (B : ℝ) (hB : 2≤B) (chi : ℝ→ℝ)
    (hchi : ∀u : ℝ,0≤chi u ∧ chi u≤1)
    (hone : ∀u : ℝ,0≤u→u≤B→chi u=1)
    (hout : ∀u : ℝ,B+1<u→chi u=0)
    (z : ℂ) (hz : 0<z.re) :
    regularizedSpectralHeat Γ C E hG z-
      ((OrbitSurface.area Γ univ).toReal : ℂ)*hyperbolicPlaneHeatDensity z-
      actualCompactHeatOrbital Γ hf (B+1) chi z=actualHeatOrbitalTail Γ chi z := by
  obtain ⟨_C,_c,_hC,_hc,h⟩:=actual_orbital_heat_gaussian_tail {z} isCompact_singleton
    (by intro w hw;simpa only [mem_singleton_iff.mp hw] using hz)
  have ht:=(h Γ hf B hB chi hchi hone z (by simp)).1
  have hcut:=heat_orbital_cutoff_identity Γ hf (B+1) (by linarith) chi hout z hz ht
  have hselberg:=(actual_selberg_heat Γ C E hG) hE hf z hz
  rw [hselberg.2.2.2]
  linear_combination hcut

/-- Uniform complex-time cutoff error for the actual closed-graph spectral
heat, with C,c chosen BEFORE all surfaces/cusp data/E/operators and cutoffs.
The empty compact is retained by equality with Heat5's honest sSup. -/
theorem actual_spectral_cutoff_uniform (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀z∈K,0<z.re) :
    ∃C c : ℝ,0<C ∧ 0<c ∧ ∀(Γ : Subgroup SL(2, ℝ))
      [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
      (Atlas : Cusps.CuspAtlas Γ) (E : Fin Atlas.count→ℂ→ActualPDE.Surface Γ→ℂ)
      (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ)),
      EisensteinIdentification Γ Atlas E → ∀hf : OrbitSurface.area Γ univ≠⊤,
      ∀B : ℝ,2≤B → ∀chi : ℝ→ℝ,(∀u : ℝ,0≤chi u ∧ chi u≤1) →
      (∀u : ℝ,0≤u→u≤B→chi u=1) → (∀u : ℝ,B+1<u→chi u=0) →
      sSup ((fun z=>‖regularizedSpectralHeat Γ Atlas E hG z-
        ((OrbitSurface.area Γ univ).toReal : ℂ)*hyperbolicPlaneHeatDensity z-
        actualCompactHeatOrbital Γ hf (B+1) chi z‖) '' K)≤
          C*(OrbitSurface.area Γ univ).toReal*Real.exp (-c*B^2) := by
  obtain ⟨C,c,hC,hc,h⟩:=actual_heat_cutoff_extension K hK hKre
  refine ⟨C,c,hC,hc,?_⟩
  intro Γ _ _ Atlas E hG hE hf B hB chi hchi hone hout
  have himage:((fun z=>‖regularizedSpectralHeat Γ Atlas E hG z-
        ((OrbitSurface.area Γ univ).toReal : ℂ)*hyperbolicPlaneHeatDensity z-
        actualCompactHeatOrbital Γ hf (B+1) chi z‖) '' K)=
      ((fun z=>‖actualHeatOrbitalTail Γ (fun _=>0) z-
        actualCompactHeatOrbital Γ hf (B+1) chi z‖) '' K) := by
    apply Set.image_congr
    intro z hz
    rw [((actual_selberg_heat Γ Atlas E hG) hE hf z (hKre z hz)).2.2.2]
    congr 1
    ring
  rw [himage]
  exact h Γ hf B hB chi hchi hone hout

end WP.V5.Stage1.RegularizedHeat.SpectralCutoff
