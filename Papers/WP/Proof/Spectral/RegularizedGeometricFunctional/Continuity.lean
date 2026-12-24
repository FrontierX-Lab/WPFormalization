import Papers.WP.Proof.Spectral.RegularizedGeometricFunctional.Definitions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Topology
universe u v w
namespace WP.V5.Stage1.RegularizedGeometric
open WP WP.External WP.V5.Spectral Set Filter
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B0 : WP.V5.Local.Joint.SourceBundle A hc}

/-- The actual source G_theta has its original critical value as theta↓0. -/
theorem geometricFunctional_tendsto_zero_source
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (heven : Function.Even f)
    (T B : ℝ) (hf : HuangTest f T B) :
    Tendsto (fun theta : ℝ=>geometricFunctional M theta f T) (𝓝[>] (0 : ℝ))
      (𝓝 (OrbitalEndpoint.criticalOrbitalFunctional M f T)) := by
  have ht := (OrbitalEndpoint.cusp_dominated_functional M W0 Slices N f hsmooth hcompact heven T B hf).comp
    (tendsto_inv_nhdsGT_zero : Tendsto (fun theta : ℝ=>theta⁻¹) (𝓝[>] (0 : ℝ)) atTop)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with theta htheta
  change (theta⁻¹)⁻¹*PositiveFunctional.orbitalFunctional M theta⁻¹ f T=geometricFunctional M theta f T
  rw [inv_inv,geometricFunctional_pos M theta htheta f T]

/-- Scalar continuity for fixed original compact smooth test throughout the
actual theta>=0 family, including its lawful critical endpoint. -/
theorem geometricFunctional_continuousOn_source
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (heven : Function.Even f)
    (T B : ℝ) (hf : HuangTest f T B) :
    ContinuousOn (fun theta : ℝ=>geometricFunctional M theta f T) (Ici (0 : ℝ)) := by
  obtain ⟨_hsi,_hwpi,_hmeas,_hni,_hfinite,_hsum,hcont,_huc⟩:=
    PositiveFunctional.positive_orbital_functional_finite_continuous M W0 Slices N f hsmooth hcompact heven T B hf
  have hi : ContinuousOn (fun theta : ℝ=>theta⁻¹) (Ioi (0 : ℝ)) :=
    continuousOn_id.inv₀ (fun theta htheta=>htheta.ne')
  have hp : ContinuousOn (fun theta : ℝ=>theta*PositiveFunctional.orbitalFunctional M theta⁻¹ f T)
      (Ioi (0 : ℝ)) :=
    continuousOn_id.mul (hcont.comp hi (fun theta htheta=>(show 0<theta⁻¹ from inv_pos.mpr htheta)))
  have hpos : ContinuousOn (fun theta : ℝ=>geometricFunctional M theta f T) (Ioi (0 : ℝ)) := by
    apply hp.congr
    intro theta htheta
    exact geometricFunctional_pos M theta htheta f T
  intro theta htheta
  by_cases hz : theta=0
  · subst theta
    have ht:=geometricFunctional_tendsto_zero_source M W0 Slices N f hsmooth hcompact heven T B hf
    rw [←geometricFunctional_zero M f T] at ht
    have hc0 : ContinuousWithinAt (fun theta : ℝ=>geometricFunctional M theta f T) (Ioi (0 : ℝ)) 0 := ht
    have he : insert (0 : ℝ) (Ioi (0 : ℝ))=Ici (0 : ℝ) := by
      ext x
      simp only [mem_insert_iff,mem_Ioi,mem_Ici,le_iff_eq_or_lt,eq_comm]
    rw [←he]
    exact hc0.insert
  · exact (hpos.continuousAt (isOpen_Ioi.mem_nhds (lt_of_le_of_ne htheta (Ne.symm hz)))).continuousWithinAt

/-- In particular the critical endpoint is included in compact-parameter UC. -/
theorem geometricFunctional_uniformContinuousOn_compact_source
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (heven : Function.Even f)
    (T B : ℝ) (hf : HuangTest f T B) (b : ℝ) :
    UniformContinuousOn (fun theta : ℝ=>geometricFunctional M theta f T) (Icc (0 : ℝ) b) :=
  isCompact_Icc.uniformContinuousOn_of_continuous
    ((geometricFunctional_continuousOn_source M W0 Slices N f hsmooth hcompact heven T B hf).mono
      (fun _ h=>h.1))

/-- Supporting cutoffs do not alter the actual theta-family. -/
theorem geometricFunctional_cutoff_independent (theta : ℝ) (f : ℝ→ℝ) (T U : ℝ)
    (hfT : ∀t,T < |t| → f t=0) (hfU : ∀t,U < |t| → f t=0) :
    geometricFunctional M theta f T=geometricFunctional M theta f U := by
  unfold geometricFunctional
  split_ifs with hp
  · rw [PositiveFunctional.orbitalFunctional_cutoff_independent M theta⁻¹ f T U hfT hfU]
  · exact OrbitalEndpoint.criticalOrbitalFunctional_cutoff_independent M f T U hfT hfU

/-- Original compact smooth source class alone suffices; support witnesses
are produced before the full nonnegative theta range. No spectral/heat-law
conclusion is asserted by this scalar theorem. -/
theorem geometricFunctional_smooth_source
    (W0 : WP.V5.Local.WPSource.ClassicalWPSource B0)
    (Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0)
    (N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M)
    (f : ℝ→ℝ) (hsmooth : ContDiff ℝ (⊤ : ℕ∞) f)
    (hcompact : HasCompactSupport f) (heven : Function.Even f) :
    ∃T B : ℝ,0<T ∧ 0<B ∧ HuangTest f T B ∧
      ContinuousOn (fun theta : ℝ=>geometricFunctional M theta f T) (Ici (0 : ℝ)) ∧
      (∀b : ℝ,UniformContinuousOn (fun theta : ℝ=>geometricFunctional M theta f T) (Icc (0 : ℝ) b)) := by
  obtain ⟨T,B,hT,hB,hf,_hrest⟩:=
    PositiveFunctional.positive_orbital_functional_smooth_source M W0 Slices N f hsmooth hcompact heven
  exact ⟨T,B,hT,hB,hf,
    geometricFunctional_continuousOn_source M W0 Slices N f hsmooth hcompact heven T B hf,
    fun b=>geometricFunctional_uniformContinuousOn_compact_source M W0 Slices N f hsmooth hcompact heven T B hf b⟩

end WP.V5.Stage1.RegularizedGeometric
