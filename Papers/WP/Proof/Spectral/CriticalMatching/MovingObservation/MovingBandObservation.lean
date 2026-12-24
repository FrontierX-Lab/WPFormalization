import Papers.WP.Proof.Spectral.CriticalMatching.MovingObservation.ObservationNormalization

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.MovingObservation
open Set MeasureTheory
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.MarkedQuotientTransport WP.V5.Stage1.LocalTrialTransport
open WP.V5.Stage1.CuspObservation WP.V5.Stage1.MarkedPantsFamilyProposal
open scoped UpperHalfPlane MatrixGroups ENNReal

/-- The literal period-one band has its genuine actual area. -/
theorem actual_period_band_area (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ) (hγ : γ∈primitiveParabolics Γ)
    (P : SL(2,ℝ)) (hf : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1)
    (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4) :
    ActualPDE.surfaceArea Γ (actualCuspBand Γ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e))=
      ENNReal.ofReal (2*(Real.sinh E-Real.sinh e)) := by
  let c : ParabolicCuspClass Γ := Quotient.mk _ ⟨γ,hγ⟩
  have hband : actualClosedCuspAnnulus Γ c e E=
      actualCuspBand Γ γ P 1 hf (cuspCutHeight 1 E) (cuspCutHeight 1 e) := by
    change closure (cuspRegion Γ E γ) \ cuspRegion Γ e γ=_
    exact closed_annulus_eq_actualCuspBand Γ γ hγ P 1 hf (by norm_num) e E he heE hE
  rw [←hband]
  exact actualClosedCuspAnnulus_area Γ c e E he heE hE

/-- The SAME actual normalized annulus observation is continuous under the
normal cusp-preserving marking. All annuli, their constant actual area,
measurability, actual L² raw states, and norm-one observations are supplied by
the proved geometry and integration lemmas, not a desired-observation field. -/
theorem marked_actual_band_observation_continuous
    {J : Set ℝ} (hJ : IsCompact J) (Γ₀ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ₀] [IsCancelSMul Γ₀ ℍ]
    (Γ : J → Subgroup SL(2,ℝ))
    [∀ s,DiscreteTopology (Γ s)] [∀ s,IsCancelSMul (Γ s) ℍ]
    (γ₀ : Γ₀) (hγ₀ : γ₀∈primitiveParabolics Γ₀) (P₀ : SL(2,ℝ))
    (hf₀ : inFrame P₀ γ₀=unipotent 1 ∨ inFrame P₀ γ₀=-unipotent 1)
    (γ : ∀ s,Γ s) (hγ : ∀ s,γ s∈primitiveParabolics (Γ s)) (P : J → SL(2,ℝ))
    (hf : ∀ s,inFrame (P s) (γ s)=unipotent 1 ∨ inFrame (P s) (γ s)=-unipotent 1)
    (e E : ℝ) (he : 0<e) (heE : e<E) (hE : E<1/4)
    (U : Set ℍ) (hUo : IsOpen U) (φ : ℝ → ℍ → ℍ) (Φ : ℝ × ℂ → ℂ)
    (hΦ : ∀ (s : ℝ) (z : ℍ),Φ (s,(z:ℂ))=(φ s z:ℂ))
    {Ω : Set (ℝ × ℂ)} (hΩ : IsOpen Ω) (hΦsm : ContDiffOn ℝ (⊤ : ℕ∞) Φ Ω)
    (hpos : ∀ p∈Ω,0<(Φ p).im) (hJU : ∀ s∈J,∀ z∈U,(s,(z:ℂ))∈Ω)
    (ho : ∀ s : J,_root_.Topology.IsOpenEmbedding (fun z : U => φ s.val z.val))
    (hKU : framedCompactBand P₀ (cuspCutHeight 1 E) (cuspCutHeight 1 e) ⊆ U)
    (hband : ∀ s : J,∀ x∈Icc (0:ℝ) 1,∀ h∈Icc (cuspCutHeight 1 E) (cuspCutHeight 1 e),
      φ s.val (P₀ • horizontalCoordinates.symm (x,h))=P s • horizontalCoordinates.symm (x,h))
    (q : ∀ s : J,(OrbitSurface.projection Γ₀ '' U) ≃ₜ
      (OrbitSurface.projection (Γ s) '' (φ s.val '' U)))
    (hq : ∀ (s : J) (z : U),(q s (imageProjection (OrbitSurface.projection Γ₀) U z)).val=
      OrbitSurface.projection (Γ s) (φ s.val z.val))
    (u : ActualPDE.Surface Γ₀ → ℂ) (hu : Continuous u) (hc : HasCompactSupport u)
    (hs : tsupport u ⊆ OrbitSurface.projection Γ₀ '' U) :
    let A := fun s => actualCuspBand (Γ s) (γ s) (P s) 1 (hf s) (cuspCutHeight 1 E) (cuspCutHeight 1 e)
    let f := fun s : J => transport (q s) (fun x => u x.val)
    ∃ (hfu : ∀ s,MemLp (f s) 2 (ActualPDE.surfaceArea (Γ s)))
      (hAm : ∀ s,MeasurableSet (A s)) (hfin : ∀ s,ActualPDE.surfaceArea (Γ s) (A s)≠⊤),
      (∀ s,0<ActualPDE.surfaceArea (Γ s) (A s) ∧
        ‖normalizedObservationL2 (Γ s) (A s) (hAm s) (hfin s)‖=1) ∧
      Continuous (fun s : J => inner ℂ (normalizedObservationL2 (Γ s) (A s) (hAm s) (hfin s))
        ((hfu s).toLp (f s))) := by
  let A := fun s => actualCuspBand (Γ s) (γ s) (P s) 1 (hf s) (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  let f := fun s : J => transport (q s) (fun x => u x.val)
  let A₀ := actualCuspBand Γ₀ γ₀ P₀ 1 hf₀ (cuspCutHeight 1 E) (cuspCutHeight 1 e)
  let M := ENNReal.ofReal (2*(Real.sinh E-Real.sinh e))
  have hMpos : 0<M := ENNReal.ofReal_pos.mpr (mul_pos (by norm_num)
    (sub_pos.mpr (Real.sinh_lt_sinh.mpr heE)))
  have harea (s : J) : ActualPDE.surfaceArea (Γ s) (A s)=M :=
    actual_period_band_area (Γ s) (γ s) (hγ s) (P s) (hf s) e E he heE hE
  have hAm (s : J) : MeasurableSet (A s) :=
    (isCompact_actualCuspBand (Γ s) (γ s) (P s) 1 (hf s) (by norm_num) _ _).isClosed.measurableSet
  have hfin (s : J) : ActualPDE.surfaceArea (Γ s) (A s)≠⊤ := by rw [harea];exact ENNReal.ofReal_ne_top
  have hVo (s : J) : IsOpen (OrbitSurface.projection (Γ s) '' (φ s.val '' U)) := by
    apply (OrbitSurface.isOpenQuotientMap_projection (Γ s)).isOpenMap
    have hh : (fun z : U => φ s.val z.val) '' univ=φ s.val '' U := by aesop
    rw [←hh]
    exact (ho s).isOpenMap _ isOpen_univ
  have hfc (s : J) : Continuous (f s) :=
    transport_continuous (hVo s) (q s) _ (hu.comp continuous_subtype_val) (restrict_compact u hc hs)
  have hfcompact (s : J) : HasCompactSupport (f s) := transport_compact (q s) _ (restrict_compact u hc hs)
  have hfu (s : J) : MemLp (f s) 2 (ActualPDE.surfaceArea (Γ s)) :=
    (hfc s).memLp_of_hasCompactSupport (hfcompact s)
  have hA₀compact : IsCompact A₀ := isCompact_actualCuspBand Γ₀ γ₀ P₀ 1 hf₀ (by norm_num) _ _
  have hA₀U : A₀ ⊆ OrbitSurface.projection Γ₀ '' U := by
    dsimp only [A₀]
    rw [actualCuspBand_eq_projected_period Γ₀ γ₀ P₀ hf₀]
    exact image_mono hKU
  have hi := marked_compact_observation_integral_continuous hJ Γ₀ Γ U hUo φ Φ hΦ hΩ hΦsm
    hpos hJU ho q hq u hu hc hs A₀ hA₀compact hA₀U
  have hAs (s : J) : Subtype.val '' (q s '' ((Subtype.val : (OrbitSurface.projection Γ₀ '' U) → ActualPDE.Surface Γ₀) ⁻¹' A₀))=A s :=
    marked_period_band_image Γ₀ (Γ s) γ₀ (γ s) P₀ (P s) hf₀ (hf s)
      (cuspCutHeight 1 E) (cuspCutHeight 1 e) U (φ s.val) hKU (hband s) (q s) (hq s)
  have hIntegral : Continuous (fun s : J => ∫ x in A s,f s x ∂ActualPDE.surfaceArea (Γ s)) := by
    convert hi using 1
    funext s
    rw [hAs]
  refine ⟨hfu,hAm,hfin,?_,actual_normalized_observation_continuous Γ A hAm hfin f hfu M harea hIntegral⟩
  intro s
  have hp : 0<ActualPDE.surfaceArea (Γ s) (A s) := by rw [harea];exact hMpos
  exact ⟨hp,normalizedObservationL2_norm (Γ s) (A s) (hAm s) (hfin s) hp⟩

end WP.V5.Stage1.MovingObservation
