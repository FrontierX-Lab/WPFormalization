import Papers.WP.Proof.Local.CuspLargeAllocationMean.Normalized
import Papers.WP.Proof.Local.DenseNonsimpleFirstMean.Sum
import Papers.WP.Proof.Local.NonsimpleFirstMean.Normalized

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal Topology
namespace WP.V5.CuspAllocation
open WP.V5.NonsimpleFirstMean
open WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CutSlot WP.V5.GenuineChildCut WP.V5.OrbitalVolume WP.V5.OrbitalRankless
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex WP.V5.OrbitalTypeBudget
open WP.V5.SourceLabels WP.V5.Stage1.RootedGenus WP.V5.RootRegularity WP.V5.OuterAssembly
open WP.V5.NonsimplePatternMean WP.V5.NonsimpleFiniteMean WP.V5.OrbitalPartition
open WP.V5.Stage1.NonsimpleFunctional WP.V5.OrbitalAllocation WP.V5.SourceUnbox

/-- The actual nonsimple source is genuinely WP-L1, and its original 1/n
first mean equals the full pre-existing finiteNAllocationMean at EVERY genus. Positivity,
measurability and finiteness are proved, not assumed or taken as a default
Bochner value. -/
theorem original_nonsimple_probability_mean_cusp
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) {g n:ℕ} (hg:WP.Stable g n)(hn:3≤n)
    (T:ℝ) (hT:0≤T) (hComplex:2*T/Real.pi+2<2*(g:ℝ)+(n:ℝ)) (hCusp:⌊2*T/Real.pi⌋₊+2<n)
    (f:ℝ→ℝ) (B:ℝ) (hf:HuangTest f T B) (hNonneg:∀x,0≤f x) :
    Integrable (fun X=>nonsimpleOrbital (A.model g n X) f T) (wpProbability G g n) ∧
    (∫X,nonsimpleOrbital (A.model g n X) f T/(n:ℝ) ∂wpProbability G g n)=
      WP.V5.DenseNonsimpleMean.finiteNAllocationMean M g n f T:=by
  let V(k h a:Fin (typeRange T))(p:SlotPattern k.val):ℝ:=
    if st:WP.Stable h.val (a.val+k.val) then
      ∫y:PositiveLengths (Fintype.card p.Edge),patternDensity M p h.val a.val st f T g n y
        ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T) else 0
  let U(k h a:Fin (typeRange T)):ℝ:=∑p:SlotPattern k.val,V k h a p
  let S:ℝ:=∑k:Fin (typeRange T),(k.val.factorial:ℝ)⁻¹*∑h:Fin (typeRange T),∑a:Fin (typeRange T),U k h a
  have hV(k h a:Fin (typeRange T))(p:SlotPattern k.val):0≤V k h a p:=by
    dsimp only [V]
    split_ifs with st
    · exact integral_nonneg (actual_density_nonnegative W0 Slices M N p h.val a.val st f T B hf hNonneg g n)
    · exact le_rfl
  have hU(k h a:Fin (typeRange T)):0≤U k h a:=Finset.sum_nonneg (fun p _=>hV k h a p)
  have hS:0≤S:=Finset.sum_nonneg (fun k _=>mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun h _=>Finset.sum_nonneg (fun a _=>hU k h a))))
  have hNV(k h a:Fin (typeRange T))(p:SlotPattern k.val):
      ENNReal.ofReal (V k h a p)=
      if st:WP.Stable h.val (a.val+k.val) then
        ∫⁻y:PositiveLengths (Fintype.card p.Edge),ENNReal.ofReal (patternDensity M p h.val a.val st f T g n y)
          ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T) else 0:=by
    by_cases st:WP.Stable h.val (a.val+k.val)
    · simp only [V,dite_eq_left st]
      exact ofReal_integral_eq_lintegral_ofReal
        (actual_pattern_density_integrable W0 Slices M N p h.val a.val st f T B (2*T) hf (by positivity) g n)
        (Filter.Eventually.of_forall (actual_density_nonnegative W0 Slices M N p h.val a.val st f T B hf hNonneg g n))
    · simp only [V,dite_eq_right st,ENNReal.ofReal_zero]
  have hNS:ENNReal.ofReal S=
      ∑k:Fin (typeRange T),(k.val.factorial:ℝ≥0∞)⁻¹*
        ∑h:Fin (typeRange T),∑a:Fin (typeRange T),∑p:SlotPattern k.val,
          if st:WP.Stable h.val (a.val+k.val) then
            ∫⁻y:PositiveLengths (Fintype.card p.Edge),ENNReal.ofReal (patternDensity M p h.val a.val st f T g n y)
              ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T) else 0:=by
    dsimp only [S]
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun h _=>Finset.sum_nonneg (fun a _=>hU k h a))))]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k.val)),ENNReal.ofReal_natCast]
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg (fun h _=>Finset.sum_nonneg (fun a _=>hU k h a))]
    apply Finset.sum_congr rfl
    intro h _hh
    rw [ENNReal.ofReal_sum_of_nonneg (fun a _=>hU k h a)]
    apply Finset.sum_congr rfl
    intro a _ha
    dsimp only [U]
    rw [ENNReal.ofReal_sum_of_nonneg (fun p _=>hV k h a p)]
    apply Finset.sum_congr rfl
    intro p _hp
    exact hNV k h a p
  have hNN:(∫⁻X,ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)
      ∂wpProbability G g n)=ENNReal.ofReal S:=
    (original_nonsimple_probability_NN_cusp A hcA W0 Slices M N Top hg hn T hT hComplex hCusp f B hf hNonneg).trans hNS.symm
  have hpos(X:G.Moduli g n (fun _=>0)):0≤nonsimpleOrbital (A.model g n X) f T:=
    original_nonsimple_nonnegative _ f T hNonneg
  have hst:WP.Stable g n:=by unfold WP.Stable;omega
  have hMNN:Measurable (fun X:G.Moduli g n (fun _=>0)=>ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)):=
    (original_nonsimple_wp_allocation_integral_cusp A hcA W0 Slices M N Top hst hn T hT hComplex hCusp f B hf hNonneg).1
  have he:(fun X:G.Moduli g n (fun _=>0)=>(ENNReal.ofReal (nonsimpleOrbital (A.model g n X) f T)).toReal)=
      fun X=>nonsimpleOrbital (A.model g n X) f T:=
    funext (fun X=>ENNReal.toReal_ofReal (hpos X))
  have hM:Measurable (fun X:G.Moduli g n (fun _=>0)=>nonsimpleOrbital (A.model g n X) f T):=by
    rw [←he]
    exact hMNN.ennreal_toReal
  have hInt:Integrable (fun X=>nonsimpleOrbital (A.model g n X) f T) (wpProbability G g n):=by
    apply (lintegral_ofReal_ne_top_iff_integrable hM.aestronglyMeasurable
      (Filter.Eventually.of_forall hpos)).mp
    rw [hNN]
    exact ENNReal.ofReal_ne_top
  have hReal:(∫X,nonsimpleOrbital (A.model g n X) f T ∂wpProbability G g n)=S:=by
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hpos) hInt.aestronglyMeasurable,
      hNN,ENNReal.toReal_ofReal hS]
  refine ⟨hInt,?_⟩
  rw [integral_div,hReal]
  calc
    S/(n:ℝ)=∑k:Fin (typeRange T),∑h:Fin (typeRange T),∑a:Fin (typeRange T),
        ∑p:SlotPattern k.val,if st:WP.Stable h.val (a.val+k.val) then
          (k.val.factorial:ℝ)⁻¹*((∫y:PositiveLengths (Fintype.card p.Edge),
            patternDensity M p h.val a.val st f T g n y
            ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T))/(n:ℝ)) else 0:=by
      dsimp only [S,U]
      simp_rw [Finset.sum_div,mul_div_assoc,Finset.sum_div,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _hk
      apply Finset.sum_congr rfl
      intro h _hh
      apply Finset.sum_congr rfl
      intro a _ha
      apply Finset.sum_congr rfl
      intro p _hp
      by_cases st:WP.Stable h.val (a.val+k.val)
      · simp only [V,dite_eq_left st]
      · simp only [V,dite_eq_right st,zero_div,mul_zero]
    _=WP.V5.DenseNonsimpleMean.finiteNAllocationMean M g n f T:=by
      unfold WP.V5.DenseNonsimpleMean.finiteNAllocationMean
      apply Finset.sum_congr rfl
      intro k _hk
      apply Finset.sum_congr rfl
      intro h _hh
      apply Finset.sum_congr rfl
      intro a _ha
      exact (FullSlotPattern.sum_complete_eq_exterior (fun p:SlotPattern k.val=>
        if st:WP.Stable h.val (a.val+k.val) then
          (k.val.factorial:ℝ)⁻¹*((∫y:PositiveLengths (Fintype.card p.Edge),
            patternDensity M p h.val a.val st f T g n y
            ∂orderedLengthMeasure (Fintype.card p.Edge) (2*T))/(n:ℝ)) else 0)).symm


/-- The actual source 1/n mean at ALL genera under one explicit test-window
cusp prefix. All stability, area and exterior gates are DERIVED. -/
theorem original_nonsimple_probability_n_mean_large_cusp
    {P:PsiTheory} {G:WeilPeterssonGeometry.{u,v} P}
    {H:HyperbolicCurveGeometry.{u,v,w} G} (A:AmbientRealization H) (hcA:CompleteAmbient A)
    {SB:SourceBundle A hcA} (W0:ClassicalWPSource SB) (Slices:ClassicalBorderedSlices W0)
    (M:HuangBorderedModuliFamily.{u,v,w} G) (N:NativeBorderedFamilySource Slices M)
    (Top:MulticurveTopology.{u,v,w,z} G H) (g n:ℕ)
    (f:ℝ→ℝ)(T B:ℝ)(hf:HuangTest f T B)(hNonneg:∀x,0≤f x)
    (hn:⌊2*T/Real.pi⌋₊+3≤n):
    Integrable (fun X=>nonsimpleOrbital (A.model g n X) f T) (wpProbability G g n) ∧
    (∫X,nonsimpleOrbital (A.model g n X) f T/(n:ℝ) ∂wpProbability G g n)=
      WP.V5.DenseNonsimpleMean.finiteNAllocationMean M g n f T:=by
  have hn3:3≤n:=by omega
  have hg:WP.Stable g n:=by unfold WP.Stable;omega
  have hCusp:⌊2*T/Real.pi⌋₊+2<n:=by omega
  have hfloor:=Nat.lt_floor_add_one (2*T/Real.pi)
  have hnR:((⌊2*T/Real.pi⌋₊:ℕ):ℝ)+3≤(n:ℝ):=by exact_mod_cast hn
  have hComplex:2*T/Real.pi+2<2*(g:ℝ)+(n:ℝ):=by
    have hgR:0≤(g:ℝ):=Nat.cast_nonneg g
    linarith
  exact original_nonsimple_probability_mean_cusp A hcA W0 Slices M N Top hg hn3
    T hf.1 hComplex hCusp f B hf hNonneg

end WP.V5.CuspAllocation
