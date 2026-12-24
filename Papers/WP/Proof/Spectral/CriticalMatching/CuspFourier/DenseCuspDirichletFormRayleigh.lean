import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspDirichletFormGraph

/-! Equality of the spectral form Rayleigh infimum and the paper's
original weak zero-extension Rayleigh infimum on the same core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.DenseCuspZero

open MeasureTheory Set Filter
open scoped UpperHalfPlane MatrixGroups ENNReal _root_.Topology
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.Spectral.RelativeGeodesic WP.V5.DenseSpectral.ActualDualEnergy

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

local notation "area" => ActualPDE.surfaceArea Γ

/-- The actual complex Dirichlet form Rayleigh bottom, before invoking
the representation theorem for the associated operator. -/
def polarizedCoreDirichletBottom (M : Set (ActualPDE.Surface Γ)) : ℝ≥0∞ :=
  ⨅ (u : closedCoreFormGraph M) (_ : coreFormProjection M u ≠ 0),
    ENNReal.ofReal (actualDirichletPolarization M u u).re /
      ENNReal.ofReal (‖coreFormProjection M u‖ ^ 2)

/-- The spectral form uses the literal inner product of the closed
Hilbert norm and the same original core L² inclusion. -/
theorem actualDirichletPolarization_inner (M : Set (ActualPDE.Surface Γ))
    (u v : closedCoreFormGraph M) :
    inner ℂ u v =
      inner ℂ (coreFormProjection M u) (coreFormProjection M v) + actualDirichletPolarization M u v :=
  WithLp.prod_inner_apply (𝕜 := ℂ) (u : CoreFormAmbient M) (v : CoreFormAmbient M)

private theorem smooth_core_mass_eq (M : Set (ActualPDE.Surface Γ))
    (f : ActualPDE.Surface Γ → ℂ) (hf : MemLp f 2 area)
    (hs : tsupport f ⊆ interior M) :
    squareMass f univ = ENNReal.ofReal (‖(hf.mono_measure (Measure.restrict_le_self (s := interior M))).toLp f‖ ^ 2) := by
  let hR := hf.mono_measure (Measure.restrict_le_self (s := interior M))
  have hEq : coreZeroExtension M (hR.toLp f) = hf.toLp f :=
    coreZeroExtension_toLp_of_supported M f hf hR (Eventually.of_forall fun x hx =>
      image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))
  have hNorm := (coreZeroExtension M).norm_map (hR.toLp f)
  rw [hEq] at hNorm
  rw [squareMass,Measure.restrict_univ,l2_square_mass_eq area hf]
  rw [hNorm]

/-- The lower bound from the genuine smooth Rayleigh infimum applies to
each corresponding nonzero mass point of the actual smooth form graph. -/
theorem smoothCoreDirichletBottom_le_formGraph_rayleigh (M : Set (ActualPDE.Surface Γ))
    {u : CoreFormAmbient M} (hu : u ∈ smoothCoreFormGraph M) (hMass : u.fst ≠ 0) :
    smoothCoreDirichletBottom M ≤ ENNReal.ofReal (‖u.snd‖^2) / ENNReal.ofReal (‖u.fst‖^2) := by
  obtain ⟨f,hf,hc,hs,hR,hEnergy⟩ := smoothCoreFormGraph_exists_test M hu
  have hE : weakEnergy Γ f < ⊤ := hEnergy.trans_lt ENNReal.ofReal_lt_top
  have hOut : hf.2.toLp f ≠ 0 := by
    intro h0
    have hExt := coreZeroExtension_toLp_of_supported M f hf.2
      (hf.2.mono_measure (Measure.restrict_le_self (s := interior M)))
      (Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))
    rw [← hR,h0] at hExt
    exact hMass ((coreZeroExtension M).injective (hExt.trans (map_zero _).symm))
  rw [← hEnergy, hR, ← smooth_core_mass_eq M f hf.2 hs]
  exact iInf_le_of_le f (iInf_le_of_le hf (iInf_le_of_le hOut (iInf_le_of_le hc
    (iInf_le_of_le hs (iInf_le_of_le hE le_rfl)))))

/-- Both Rayleigh infima coincide on the actual core. The argument uses
the genuine smooth core and approximation of both Hilbert coordinates. -/
theorem polarizedCoreDirichletBottom_eq_original (M : Set (ActualPDE.Surface Γ)) :
    polarizedCoreDirichletBottom M = coreDirichletBottom M := by
  rw [coreDirichletBottom_eq_smoothCoreBottom]
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun hf => le_iInf fun hn => le_iInf fun hc =>
      le_iInf fun hs => le_iInf fun hE => ?_
    obtain ⟨p,hp,hMass,hEnergy⟩ := exists_smoothCoreFormGraph_vector M f hf hc hs hE
    let u : closedCoreFormGraph M := ⟨p,(smoothCoreFormGraph M).le_topologicalClosure hp⟩
    have hOut : coreFormProjection M u ≠ 0 := by
      intro h0
      have hExt := coreZeroExtension_toLp_of_supported M f hf.2
        (hf.2.mono_measure (Measure.restrict_le_self (s := interior M)))
        (Eventually.of_forall fun x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)))
      rw [coreFormProjection_apply] at h0
      change p.fst = 0 at h0
      rw [← hMass,h0,map_zero] at hExt
      exact hn hExt.symm
    rw [hEnergy, smooth_core_mass_eq M f hf.2 hs, ← hMass]
    exact iInf_le_of_le u (iInf_le_of_le hOut (by
      rw [actualDirichletPolarization_diagonal,coreFormProjection_apply]))
  · refine le_iInf fun u => le_iInf fun hu => ?_
    rw [actualDirichletPolarization_diagonal,coreFormProjection_apply] at *
    obtain ⟨p,hp,hLim⟩ := exists_smoothCoreFormGraph_seq M u
    have hA := (WithLp.continuous_fst 2 (CoreL2 M) (CoreGradientL2 Γ)).tendsto (u : CoreFormAmbient M) |>.comp hLim
    have hB := (WithLp.continuous_snd 2 (CoreL2 M) (CoreGradientL2 Γ)).tendsto (u : CoreFormAmbient M) |>.comp hLim
    have hAE : Tendsto (fun n => (p n).fst) atTop (𝓝 (u : CoreFormAmbient M).fst) := hA
    have hBE : Tendsto (fun n => (p n).snd) atTop (𝓝 (u : CoreFormAmbient M).snd) := hB
    have hNonzero : ENNReal.ofReal (‖(u : CoreFormAmbient M).fst‖^2) ≠ 0 :=
      ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hu)))
    have hLimit := ENNReal.Tendsto.div (ENNReal.tendsto_ofReal (hBE.norm.pow 2)) (Or.inr hNonzero)
      (ENNReal.tendsto_ofReal (hAE.norm.pow 2)) (Or.inl ENNReal.ofReal_ne_top)
    apply ge_of_tendsto hLimit
    filter_upwards [hAE.eventually ((isClosed_singleton (x := (0 : CoreL2 M))).isOpen_compl.eventually_mem hu)]
      with n hNZ
    exact smoothCoreDirichletBottom_le_formGraph_rayleigh M (hp n) hNZ

end WP.V5.Stage1.DenseCuspZero
