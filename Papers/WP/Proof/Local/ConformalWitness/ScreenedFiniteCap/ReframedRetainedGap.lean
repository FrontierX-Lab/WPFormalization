import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.RetainedDisplacementGap
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IsometricScreenData
import Papers.WP.Proof.Spectral.Funnel.QuotientConjugacy.ConjugateCore

/-! The generating window may be centered on any point of the same
physical cap. Transport the resulting deck gap back to the retained lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreCover WP.V5.Local.WindowGroup WP.V5.Local.BallBorel
open WP.V5.Local.WordGraphBorel WP.V5.Local.AreaRootedClasses WP.V5.Local.TupleIntegral
open WP.V5.Stage1 WP.V5.Spectral.QuotientConjugacyProof

private theorem reframed_deck_conjugacy (Γ : SurfaceGroup) (g : PSL2) :
    IsometricDeckConjugacy Γ (reframedSurface Γ g) (pslToIsometryHom g⁻¹) := by
  let E := pslToIsometryHom g⁻¹
  have h : (MulAut.conj E).toMonoidHom.comp pslToIsometryHom =
      pslToIsometryHom.comp (MulAut.conj g⁻¹).toMonoidHom := by
    apply MonoidHom.ext
    intro a
    change E*pslToIsometryHom a*E⁻¹ = pslToIsometryHom (g⁻¹*a*(g⁻¹)⁻¹)
    simp only [map_mul,map_inv,E]
  change (Γ.val.group.map pslToIsometryHom).map (MulAut.conj E).toMonoidHom = _
  rw [Subgroup.map_map,h,← Subgroup.map_map,reframed_group_map]

/-- A generating window on a reframing of the given cap constrains
every nondeep physical point of the original one. -/
theorem retained_displacement_gap_of_reframed_generating_window
    (Γ : SurfaceGroup) (g : PSL2) (N : ℕ)
    (hGen : generatedGroup (actualFullWindow (reframedSurface Γ g) N) =
      (reframedSurface Γ g).val.group)
    (hNC : ¬ IsCyclic (Deck Γ)) (b : PSL2)
    (hb : IsPrimitiveIn Γ.val.group b) (hAxB : IsAxial b) (hSB : hasSimpleWaistTrace Γ b)
    (hFront : frontier (coreDomain Γ.val.group) ⊆ translatedAxis Γ b)
    (t r : ℝ) (hShort : 2*r ≤ 1/2)
    (hBoundary : 2*r ≤ pslWaistLength b)
    (hCusp : 2*r ≤ 2*Real.arsinh (Real.exp (-t)/2))
    (hI : Real.exp (2*(N : ℝ))*Real.sinh r ≤ Real.sinh (1/4))
    (z : ℍ) (hz : ¬groupDeepCusp Γ z t) :
    ∀ a ∈ Γ.val.group, a ≠ 1 → 2*r ≤ dist z (a • z) := by
  let Δ := reframedSurface Γ g
  let E := pslToIsometryHom g⁻¹
  let hE := reframed_deck_conjugacy Γ g
  let e := isometricDeckEquiv Γ Δ E hE
  let b₀ : Deck Γ := ⟨b,hb.1⟩
  let b₁ := e b₀
  let : DiscreteTopology (Deck Δ) := Δ.property.1
  let ld := CoherentLift.classicalLift Δ.val.group Δ.property.2
  have hNC' : ¬ IsCyclic (Deck Δ) :=
    fun h => hNC (isCyclic_of_surjective _ e.symm.surjective)
  have hb' := (primitive_isometricDeckEquiv_iff hE b₀).mpr hb
  have hAxB' := (axial_isometricDeckEquiv_iff hE b₀).mpr hAxB
  have hSB' := (simple_isometricDeckEquiv_iff hE b₀ hAxB).mpr hSB
  have hFront' : frontier (coreDomain Δ.val.group) ⊆ translatedAxis Δ (b₁ : PSL2) := by
    have hCore : coreDomain Δ.val.group = E '' coreDomain Γ.val.group :=
      conjugate_coreDomain Γ Δ g⁻¹ (reframed_group_map Γ g)
    have hCoreFront : frontier (coreDomain Δ.val.group) =
        E '' frontier (coreDomain Γ.val.group) := by
      rw [hCore]
      exact (E.toHomeomorph.image_frontier _).symm
    rw [hCoreFront,translatedAxis_isometricDeckEquiv hE b₀ hAxB]
    exact image_mono hFront
  have hBoundary' : 2*r ≤ pslWaistLength (b₁ : PSL2) := by
    exact hBoundary.trans_eq (pslWaistLength_isometricDeckEquiv hE b₀ hAxB).symm
  have hz' : ¬groupDeepCusp Δ (E z) t :=
    fun hz' => hz ((groupDeepCusp_isometricDeckConjugacy_iff hE z t).mp hz')
  intro a ha ha1
  let a₀ : Deck Γ := ⟨a,ha⟩
  let a₁ := e a₀
  have ha₁ : (a₁ : PSL2) ≠ 1 := by
    intro h
    apply ha1
    exact congrArg Subtype.val (e.injective ((Subtype.ext h).trans (map_one e).symm))
  have hGap := retained_displacement_gap_of_generating_window Δ ld N hGen hNC' (b₁ : PSL2)
    hb' hAxB' hSB' hFront' t r hShort hBoundary' hCusp hI (E z) hz' a₁.val a₁.property ha₁
  exact hGap.trans_eq (dist_isometricDeckEquiv hE a₀ z)

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
