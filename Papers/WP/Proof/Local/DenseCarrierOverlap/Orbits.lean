import Papers.WP.Proof.Local.DenseCarrierOverlap.Bound
import Papers.WP.Proof.Combinatorics.RootedOrbit.OrbitSum
import Papers.WP.Proof.Local.RootedOrbitLinear.Orders

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set Filter MeasureTheory
open scoped Classical ENNReal BigOperators Topology
namespace WP.V5.DenseOverlap
open WP.External WP.Critical WP.RandomGeometry WP.V5.GenuineChildCut
open WP.V5.Stage1.CarrierCount WP.V5.Stage1.RootedCutCover WP.V5.Stage1.ProfileCover
open WP.V5.Stage1.RootedOrbitLinear
attribute [local instance] sourceOrbitFintype
variable (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 (H:HyperbolicCurveGeometry.{u,v,w} G)(T:MulticurveTopology.{u,v,w,z} G H)

/-- Complete original class/root sum is eventually O(n) in the actual
dense regime. All bounded root templates come from the proved finite
source list; neither a count nor a classifier bound is assumed. -/
theorem actual_eligible_orbit_dense_linear (r M:ℕ)(W:ℝ)(hW:0≤W)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop):
 ∃C:ℝ,0<C ∧∀ᶠm in atTop,∀x:Fin r→ℝ,(∀e,x e∈Icc (0:ℝ) W)→
  (∑'o:T.Orbit (gs m) (ns m) r,((eligibleRoots (T.cut o) M).card:ℝ≥0∞)*
   ENNReal.ofReal ((T.cut o).volumeProduct G x/cuspVolume G (gs m) (ns m)))≤
   ENNReal.ofReal (C*(ns m:ℝ)):=by
 have family(t:{t:RootTemplate r M//t.Valid}):=
  eventually_one_root_kernel_linear (G:=G) t.val.skeleton t.property.1 t.val.root
   t.property.2.1 t.val.genera t.val.cuspCounts
   (by simpa only [RootTemplate.genera_root,RootTemplate.cuspCounts_root] using t.property.2.2.1)
   gs ns hg hd W hW
 choose Cs hCs hBounds using family
 let C:ℝ:=1+∑t:{t:RootTemplate r M//t.Valid},Cs t
 have hC:0<C:=by
  have hh:=Finset.sum_nonneg (fun t (_:t∈Finset.univ)=>(hCs t).le)
  dsimp only [C];linarith
 refine ⟨C,hC,?_⟩
 have hAll:∀ᶠm in atTop,∀t:{t:RootTemplate r M//t.Valid},
  ∀x:Fin r→ℝ,(∀e,x e∈Icc (0:ℝ) W)→
   WP.V5.Stage1.RootedGenus.jointKernel P G t.val.skeleton {t.val.root} t.val.genera t.val.cuspCounts
    (gs m) (ns m) x/cuspVolume G (gs m) (ns m)≤Cs t*(ns m:ℝ):=
  eventually_all.mpr hBounds
 filter_upwards [hAll] with m hm
 intro x hx
 have hpoint(t:{t:RootTemplate r M//t.Valid}):
  (∑'o:CutGraphOrbits.Orbits T t.val.skeleton (g:=gs m) (n:=ns m),
   templateWeight T t (fun o=>ENNReal.ofReal ((T.cut o).volumeProduct G x/cuspVolume G (gs m) (ns m))) o)
   ≤ENNReal.ofReal (Cs t*(ns m:ℝ)):=by
  rw [template_normalized_weight_eq_source]
  apply ENNReal.ofReal_le_ofReal
  have hs:=WP.V5.Stage1.RootedOrbit.actual_orbit_sum_le_joint P G H T (g:=gs m) (n:=ns m) t.val.skeleton t.property.1
   (rootFixedOrbits T (g:=gs m) (n:=ns m) t.val.skeleton Finset.univ {t.val.root} t.val.genera t.val.cuspCounts)
   {t.val.root} t.val.genera t.val.cuspCounts
   (by intro o ho;exact (Finset.mem_filter.mp ho).2.1)
   (by intro o ho;exact (Finset.mem_filter.mp ho).2.2) x (fun e=>(hx e).1)
  exact (div_le_div_of_nonneg_right hs ENNReal.toReal_nonneg).trans (hm t x hx)
 calc
  _≤∑'t:{t:RootTemplate r M//t.Valid},
    ∑'o:CutGraphOrbits.Orbits T t.val.skeleton (g:=gs m) (n:=ns m),
     templateWeight T t (fun o=>ENNReal.ofReal ((T.cut o).volumeProduct G x/cuspVolume G (gs m) (ns m))) o:=
    eligible_card_weight_le_template_sum T M _
  _≤∑'t:{t:RootTemplate r M//t.Valid},ENNReal.ofReal (Cs t*(ns m:ℝ)):=ENNReal.tsum_le_tsum hpoint
  _=ENNReal.ofReal ((∑t:{t:RootTemplate r M//t.Valid},Cs t)*(ns m:ℝ)):=by
   rw [tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun t _=>mul_nonneg (hCs t).le (Nat.cast_nonneg _)),Finset.sum_mul]
  _≤_:=by
   apply ENNReal.ofReal_le_ofReal
   apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
   dsimp only [C];linarith

/-- ALL cut orders with original inverse factorial/orientation index,
actual positive-edge box and physical Jacobian have genuine O(n) mean. -/
theorem actual_all_orders_dense_linear (M:ℕ)(W:ℝ)(hW:0≤W)
 (gs ns:ℕ→ℕ)(hg:Tendsto gs atTop atTop)
 (hd:Tendsto (fun m=>(ns m:ℝ)/(gs m:ℝ)) atTop atTop):
 ∃C:ℝ,0<C ∧∀ᶠm in atTop,
  (∑r∈Finset.range (M+3),(r.factorial:ℝ≥0∞)⁻¹*
   ∑o:T.Orbit (gs m) (ns m) r,((T.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
    ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤W},
     (((eligibleRoots (T.cut o) M).card:ℝ≥0∞)*
      ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G (gs m) (ns m)))*
       ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)≤ENNReal.ofReal (C*(ns m:ℝ)):=by
 have family(r:Fin (M+3)):=actual_eligible_orbit_dense_linear P G H T r.val M W hW gs ns hg hd
 choose Cs hCs hBounds using family
 let C:ℝ:=1+∑r:Fin (M+3),Cs r*(W^2/2)^r.val
 have hC:0<C:=by
  have hh:0≤∑r:Fin (M+3),Cs r*(W^2/2)^r.val:=
   Finset.sum_nonneg (fun r (_:r∈Finset.univ)=>mul_nonneg (hCs r).le (by positivity))
  dsimp only [C];linarith
 refine ⟨C,hC,?_⟩
 have hAll:=eventually_all.mpr hBounds
 filter_upwards [hAll] with m hm
 rw [←Fin.sum_univ_eq_sum_range]
 have hp(r:Fin (M+3)):
  (r.val.factorial:ℝ≥0∞)⁻¹*(∑o:T.Orbit (gs m) (ns m) r.val,
    ((T.cut o).orientationStabilizerIndex:ℝ≥0∞)⁻¹*
     ∫⁻x:PositiveLengths r.val in {x|∀e,x.val e≤W},
      (((eligibleRoots (T.cut o) M).card:ℝ≥0∞)*
       ENNReal.ofReal ((T.cut o).volumeProduct G x.val/cuspVolume G (gs m) (ns m)))*
        ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure)≤
   ENNReal.ofReal ((Cs r*(W^2/2)^r.val)*(ns m:ℝ)):=by
  have hfact:(r.val.factorial:ℝ≥0∞)⁻¹≤1:=by
   apply ENNReal.inv_le_one.mpr
   exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos r.val)
  refine ((mul_le_mul' hfact le_rfl).trans_eq (one_mul _)).trans ?_
  have hb:=actual_normalized_length_sum_le T W (Cs r*(ns m:ℝ)) hW (mul_nonneg (hCs r).le (Nat.cast_nonneg _)) (hm r)
  refine hb.trans_eq ?_
  congr 1
  ring
 calc
  _≤∑r:Fin (M+3),ENNReal.ofReal ((Cs r*(W^2/2)^r.val)*(ns m:ℝ)):=Finset.sum_le_sum (fun r _=>hp r)
  _=ENNReal.ofReal ((∑r:Fin (M+3),Cs r*(W^2/2)^r.val)*(ns m:ℝ)):=by
   rw [←ENNReal.ofReal_sum_of_nonneg (fun r _=>mul_nonneg (mul_nonneg (hCs r).le (by positivity)) (Nat.cast_nonneg _)),Finset.sum_mul]
  _≤_:=by
   apply ENNReal.ofReal_le_ofReal
   apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
   dsimp only [C];linarith

end WP.V5.DenseOverlap
