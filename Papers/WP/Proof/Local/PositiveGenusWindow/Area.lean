import Papers.WP.Proof.Local.PositiveGenusWindow.Mean
import Papers.WP.Proof.Local.ActualFiniteDensityMean.Rescale

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace WP.V5.Local.PositiveGenusWindow
open WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading WP.V5.Stage1.CarrierCut
open WP.V5.Local.ParabolicMean

/-- The original physical-area reciprocal tends to zero in the source
regime, derived from its actual genus/area scale and g -> infinity. -/
theorem physical_area_inv_tendsto_zero (gs ns : ℕ→ℕ)
    (hs : ∀m,WP.Stable (gs m) (ns m)) (hg : Tendsto gs atTop atTop)
    (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)) :
    Tendsto (fun m=>(physicalArea (gs m) (ns m))⁻¹) atTop (𝓝 0) := by
  have hgr : Tendsto (fun m=>(gs m:ℝ)) atTop atTop:=tendsto_natCast_atTop_iff.mpr hg
  have hi:=tendsto_inv_atTop_zero.comp hgr
  have ht:=(WP.V5.FiniteMean.genus_area_scale_tendsto gs ns hs hg lam hlam hd).mul hi
  simp only [mul_zero] at ht
  apply ht.congr'
  filter_upwards [hg.eventually_ge_atTop 1] with m hm
  have hg0 : (gs m:ℝ)≠0:=by exact_mod_cast (show gs m≠0 by omega)
  have ha0 : physicalArea (gs m) (ns m)≠0:=(physicalArea_pos _ _ (hs m)).ne'
  simp only [Function.comp_def]
  field_simp [hg0,ha0]

/-- The REAL complete positive-genus rooted count has vanishing actual-area
normalized expectation, uniformly before ALL physical subboxes. The eventual
finite NN expectation is explicit, so no toReal(infinity) default is used. -/
theorem actual_positive_genus_area_normalized_expectation
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T)
    {r q : ℕ} (S : CutSkeleton r q) (hS : S.Connected) (U : Finset (Fin q))
    (hU : U.card=1)
    (hCover : ∀f : Fin r,S.edgeVertex (f,0)∈U ∨ S.edgeVertex (f,1)∈U)
    (h d : Fin q→ℕ) (hRoot : ∀i∈U,Stable (h i) (S.degree i+d i))
    (hpos : 0<∑i∈U,h i) (L0 : ℝ) (hL0 : 0≤L0)
    (gs ns : ℕ→ℕ) (hs : ∀m,WP.Stable (gs m) (ns m))
    (hg : Tendsto gs atTop atTop) (lam : ℝ) (hlam : 0<lam)
    (hd : Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop (𝓝 lam)) :
    (∀ᶠm : ℕ in atTop,∀I : Fin r→Set ℝ,
      (∀f,MeasurableSet (I f))→(∀f,I f⊆Icc (0:ℝ) L0)→
        (∫⁻X,subsetStatistic T S U h (rootedClassSet T S U h d) (pantsWindowTest I) X
          ∂wpProbability G (gs m) (ns m))≠∞) ∧
    ∀eps : ℝ,0<eps→∀ᶠm : ℕ in atTop,∀I : Fin r→Set ℝ,
      (∀f,MeasurableSet (I f))→(∀f,I f⊆Icc (0:ℝ) L0)→
        ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*
          (∫⁻X,subsetStatistic T S U h (rootedClassSet T S U h d) (pantsWindowTest I) X
            ∂wpProbability G (gs m) (ns m))≤ENNReal.ofReal eps := by
  obtain ⟨B,hB,hBound⟩:=actual_positive_genus_count_eventually_bounded
    P G H T MI S hS U hU hCover h d hRoot hpos L0 hL0 gs ns hg lam hlam hd
  refine ⟨?_,?_⟩
  · filter_upwards [hBound] with m hm
    intro I hI hbox
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hm I hI hbox)
  · intro eps heps
    have ht:= (physical_area_inv_tendsto_zero gs ns hs hg lam hlam hd).const_mul B
    simp only [mul_zero] at ht
    have hsmall:= (tendsto_order.mp ht).2 eps heps
    filter_upwards [hBound,hsmall] with m hm hsm
    intro I hI hbox
    have ha : 0<physicalArea (gs m) (ns m):=physicalArea_pos _ _ (hs m)
    calc
      _≤ENNReal.ofReal ((physicalArea (gs m) (ns m))⁻¹)*ENNReal.ofReal B:=
        mul_le_mul' le_rfl (hm I hI hbox)
      _=ENNReal.ofReal (B*(physicalArea (gs m) (ns m))⁻¹):=by
        rw [←ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
        congr 1
        ring
      _≤ENNReal.ofReal eps:=ENNReal.ofReal_le_ofReal hsm.le

end WP.V5.Local.PositiveGenusWindow
