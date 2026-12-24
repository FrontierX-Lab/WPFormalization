import Papers.WP.Proof.Spectral.ActualInverseCollar.Comparison

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.InverseCollarChain
open WP WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.FilledLowSpace WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.SourceCuspFilling
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.InverseShort WP.V5.Spectral.NetLowCount WP.V5.Task2.CriticalMoving
open WP.V5.Geometry.ConformalNormal Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable {Gamma:SurfaceGroup}{n:ℕ}(C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩
local instance : CompactSpace (FilledPoint C.lift.group):=normal_source_filling_compact C

lemma selected_inverse_eq :
 (∑c∈sourceShortClasses C,(Classes.length C.lift.group c)⁻¹)=
 shortInverseClassSum C.lift.group (source_actual_area_finite C) collarDelta:=by
 change (∑c∈ActualSurface.shortClassesOfFiniteArea C.lift.group (source_actual_area_finite C) collarDelta,
   (Classes.length C.lift.group c)⁻¹)=_
 simp only [shortInverseClassSum,one_div]

lemma inverse_nonnegative :
 0 ≤ shortInverseClassSum C.lift.group (source_actual_area_finite C) collarDelta:=by
 unfold shortInverseClassSum
 exact Finset.sum_nonneg (fun _ _=>one_div_nonneg.mpr (Classes.length_pos _ _).le)

/-- The genuine actual modified area gives the paper g+n+Z envelope,
with an explicit absolute coefficient. No genus/cusp bound is assumed. -/
theorem modified_area_genus_inverse_upper (g:ℕ)(hs:Stable g n)
 (hArea:OrbitSurface.area C.lift.group univ=ENNReal.ofReal (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)))):
 (filledModifiedMeasure C univ).toReal ≤ 
  (4*Real.pi+100*collarB^2)*((g:ℝ)+(n:ℝ)+
    shortInverseClassSum C.lift.group (source_actual_area_finite C) collarDelta):=by
 have hz:=inverse_nonnegative C
 have h:=modified_area_upper C
 rw [selected_inverse_eq C] at h
 have hfin:OrbitSurface.area C.lift.group univ≠⊤:=source_actual_area_finite C
 have hr:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin,ENNReal.ofReal_ne_top⟩) h
 rw [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top,hArea] at hr
 have hgb:0 ≤ 2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)):=by
   have hh:(2:ℝ)<2*(g:ℝ)+(n:ℝ):=by exact_mod_cast hs
   exact mul_nonneg (by positivity) (by linarith)
 rw [ENNReal.toReal_ofReal hgb,
   ENNReal.toReal_ofReal (mul_nonneg (by positivity) hz)] at hr
 apply hr.trans
 have hg:0 ≤ (g:ℝ):=Nat.cast_nonneg _
 have hn:0 ≤ (n:ℝ):=Nat.cast_nonneg _
 have hp:=Real.pi_pos
 have hgC:=mul_nonneg (show 0 ≤ 100*collarB^2 by positivity) hg
 have hnC:=mul_nonneg (show 0 ≤ 100*collarB^2 by positivity) hn
 have hzP:=mul_nonneg (show 0 ≤ 4*Real.pi by positivity) hz
 have hnP:=mul_nonneg (show 0 ≤ 2*Real.pi by positivity) hn
 nlinarith

/-- The actual M-spectrum budget is unconditional and precedes ALL
surface groups, labels, genus/cusp data, roots and small thresholds.
No normal minmax input is needed for this second displayed inequality. -/
theorem modified_count_genus_inverse_budget :
 ∃K t0:ℝ,0<K ∧0<t0 ∧t0<1/4 ∧t0 ≤ 1/16 ∧
 ∀(Gamma:SurfaceGroup)(n:ℕ)(C:LabelledCuspGeometry Gamma n),
  ∀g:ℕ,Stable g n→
   OrbitSurface.area C.lift.group univ=ENNReal.ofReal (2*Real.pi*(2*(g:ℝ)-2+(n:ℝ)))→
  ∀root:FilledPoint C.lift.group,∀t∈Ioc (0:ℝ) t0,
   positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization
     (2*normMassConstant*t)≠⊤ ∧
   ((positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization
       (2*normMassConstant*t)).toNat:ℝ) ≤ 
     K*((g:ℝ)+(n:ℝ)+shortInverseClassSum C.lift.group
       (source_actual_area_finite C) collarDelta)*Real.sqrt t:=by
 obtain ⟨k,hk,hcurv⟩:=WP.V5.Spectral.ModifiedLocalModels.actual_original_curvature_uniform
 obtain ⟨eps,heps,hinj⟩:=WP.V5.Spectral.UniformInjectivity.actual_uniform_global_injectivity
 obtain ⟨A,s0,hA,hs0,hcount⟩:=bounded_geometry_positive_low_count k eps hk.le heps
 let D:=4*Real.pi+100*collarB^2
 have hD:0<D:=by dsimp only [D];positivity
 refine ⟨A*D*Real.sqrt 18,min (1/16) (s0/18),by positivity,
   lt_min (by norm_num) (div_pos hs0 (by norm_num)),
   lt_of_le_of_lt (min_le_left _ _) (by norm_num),min_le_left _ _,?_⟩
 intro Gamma n C g hs hArea root t ht
 let : DiscreteTopology C.lift.group:=C.discrete
 let : IsCancelSMul C.lift.group ℍ:=C.free
 let : MeasurableSpace (FilledPoint C.lift.group):=borel _
 let : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩
 let : CompactSpace (FilledPoint C.lift.group):=normal_source_filling_compact C
 let X:=sourcePointed C root
 let G:=sourceGeometry C root
 let : CompactSpace X:=inferInstanceAs (CompactSpace (FilledPoint C.lift.group))
 let : ConnectedSpace X:=inferInstanceAs (ConnectedSpace (FilledPoint C.lift.group))
 have hc:∀i z,letI:=G.charts
   z∈(G.atlas.chart i).target→|localCurvature G.weight i z| ≤ k:=by
   intro i z hz
   exact hcurv Gamma n C (chartBase C i) z hz
 have hsmall:18*t ≤ s0:=by
   have h:=ht.2.trans (min_le_right (1/16:ℝ) (s0/18))
   linarith
 have hh:=hcount X G hc (hinj Gamma n C) (18*t)
   ⟨mul_pos (by norm_num) ht.1,hsmall⟩
 refine ⟨by simpa only [twice_norm_mass] using hh.1,?_⟩
 have harea:=modified_area_genus_inverse_upper C g hs hArea
 have hbound:((positiveEigenCount X G.toConformalRealization (18*t)).toNat:ℝ) ≤ 
   A*(filledModifiedMeasure C univ).toReal*Real.sqrt (18*t):=by
   have h:=hh.2
   change _ ≤ A*(areaMeasure (actualWeight C) univ).toReal*Real.sqrt (18*t) at h
   rw [actual_weight_area_eq_modified_measure C] at h
   exact h
 rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 18)] at hbound
 have henv:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left harea hA.le)
   (mul_nonneg (Real.sqrt_nonneg 18) (Real.sqrt_nonneg t))
 dsimp only [D] at *
 simp only [twice_norm_mass]
 change _ ≤ _
 exact (hbound.trans henv).trans_eq (by ring)

/-- Full paper chain, conditional only on the developing ordinary NORMAL
compact minmax target. The final source theorem will supply that exact
ordinary inhabitant internally; no paper result is moved into its type. -/
theorem full_chain_of_normal_minmax
 (hMinmax:WP.V5.Spectral.CompactPositiveMinmax.CompactWeakH1PositiveMinmaxTarget):
 FullInverseCollarChainTarget:=by
 obtain ⟨K,t0,hK,ht0,ht4,ht16,hBudget⟩:=modified_count_genus_inverse_budget
 refine ⟨K,t0,hK,ht0,ht4,ht16,?_⟩
 intro Gamma n C
 let : DiscreteTopology C.lift.group:=C.discrete
 let : IsCancelSMul C.lift.group ℍ:=C.free
 intro g hs hArea hG root t ht
 have hb:=hBudget Gamma n C g hs hArea root t ht
 obtain ⟨k,hk,hcomp⟩:=original_count_le_modified_of_normal_minmax C hMinmax hG root t ht.1.le
   (ht.2.trans ht16)
 have hNat:k ≤ (positiveEigenCount (sourcePointed C root) (sourceGeometry C root).toConformalRealization
     (2*normMassConstant*t)).toNat:=by
   simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat hcomp hb.1
 refine ⟨hb.1,by rw [hk];exact ENNReal.natCast_ne_top k,?_,hb.2⟩
 rw [hk,ENNReal.toReal_natCast]
 exact_mod_cast hNat

end WP.V5.Spectral.InverseCollarChain
