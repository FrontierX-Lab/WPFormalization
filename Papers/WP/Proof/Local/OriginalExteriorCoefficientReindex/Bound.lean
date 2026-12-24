import Papers.WP.Proof.Local.OriginalExteriorCoefficientReindex.Coefficient

/-! The actual signed WP root kernel through ALL classes and EVERY original
complete Euler genus/cusp allocation. No numeric-volume model replaces I_f. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.ExteriorSeries
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.RecoveredSigned WP.V5.CutEdgeReindex WP.V5.SlotMatching
open WP.V5.SourceSlotRealization WP.Critical WP.V5.Stage1.RootedClasses WP.V5.SourceLabels WP.V5.GlobalAllocation
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
 {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
 (F:FibreFamily G)
 (hF:∀(a b:ℕ)(st:WP.Stable a b)(L:Fin b→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData a b st).referencePeripheral L),
   F a b st L hL R hR j hj f
     ((S.typeSource a b st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup
         (W0.typeData a b st).referencePeripheral L rho) R j (extendWindowTest f.val))

open WP.V5.Spectral WP.V5.RootFunctional WP.V5.NativeRootBudget
include hF in
/-- The actual old pointwise bound produces a TRUE absolute bound on the
SAME original root WP integral. M_R precedes ALL root topologies, physical
lengths, orders and bounded Borel tests; no integral/estimate field is added. -/
theorem actual_root_integral_uniform_bound :
 ∀(R:ℝ)(hR:0≤R),∃M:ℕ,
   ∀(h a k:ℕ)(st:Stable h (a+k))(x:Fin k→ℝ)(hx:∀i,0<x i)
     (j:ℕ)(hj:0<j)(f:BorelWindowTest R j)(C:ℝ),
     0≤C→(∀t,|f.val t|≤C)→
     Integrable (F h (a+k) st (carrierBoundaryLengths a x) (carrier_lengths_nonnegative a x hx)
       R hR j hj f) (G.wpMeasure h (a+k) (carrierBoundaryLengths a x)) ∧
     |sourceWPIntegral F h a k st x hx R hR j hj f|≤
       (M:ℝ)^j*C*(2*Real.pi*(2*(h:ℝ)+((a+k:ℕ):ℝ)-2)+
         (∑i,x i)*Real.sinh (R/2))*wpVolume G h (a+k) (carrierBoundaryLengths a x) :=by
 obtain ⟨K,hK,_hUnique⟩:=exists_unique_actual_fibre_family W0 S
 have hRep:∀(g n:ℕ)(st:Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
   (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
   (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
   K g n st L hL R hR j hj f ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
     WP.V5.ActualSignedFibre.signedFibre
       (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
       R j (extendWindowTest f.val):=fun g n st L hL R hR j hj f rho=>
     (hK.1 g n st L hL R hR j hj f rho).2.2
 have he:K=F:=family_ext W0 S K F hRep hF
 cases he
 intro R hR
 obtain ⟨M,hM⟩:=hK.2.2 R hR
 refine ⟨M,?_⟩
 intro h a k st x hx j hj f C hC hfC
 let L:=carrierBoundaryLengths a x
 let μ:=G.wpMeasure h (a+k) L
 let _ : IsFiniteMeasure μ:=⟨lt_top_iff_ne_top.mpr
   (G.finite_volume h (a+k) L st (carrier_lengths_nonnegative a x hx))⟩
 have hs:(∑i:Fin (a+k),L i)=∑i:Fin k,x i:=by
   dsimp [L,carrierBoundaryLengths]
   rw [Fin.sum_univ_add]
   simp
 have hb:∀Y:G.Moduli h (a+k) L,
   ‖F h (a+k) st L (carrier_lengths_nonnegative a x hx) R hR j hj f Y‖≤
     (M:ℝ)^j*C*(2*Real.pi*(2*(h:ℝ)+((a+k:ℕ):ℝ)-2)+(∑i,x i)*Real.sinh (R/2)):=by
   intro Y
   simpa only [Real.norm_eq_abs,hs] using
     hM h (a+k) st L (carrier_lengths_nonnegative a x hx) j hj f C hC hfC Y
 have hn:=norm_integral_le_of_norm_le_const (μ:=μ) (Filter.Eventually.of_forall hb)
 refine ⟨(hK.2.1 h (a+k) st L (carrier_lengths_nonnegative a x hx) R hR j hj f).2,?_⟩
 simpa only [sourceWPIntegral,Real.norm_eq_abs,wpVolume,measureReal_def,L,μ] using hn

include hF in
/-- One constant before ALL source root types, physical vectors, bounded
Borel tests and test bounds. It is independent of the PARENT g,n and all
exterior allocations. Nonempty k is the genuine exterior-side condition. -/
theorem bounded_root_integral_uniform_norm
 (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j):
 ∃C0:ℝ,0≤C0 ∧∀(h a k:ℕ)(st:Stable h (a+k)),0<k→
   2*h+a+k≤rootCap R j+2→∀(x:Fin k→ℝ)(hx:∀i,0<x i),
   (∀i,x i≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2))→
   ∀(f:BorelWindowTest R j)(C:ℝ),0≤C→(∀t,|f.val t|≤C)→
   |normalizedFunctional h a k (sourceWPIntegral F h a k st x hx R hR j hj f)|≤C0*C:=by
 obtain ⟨M,hM⟩:=actual_root_integral_uniform_bound W0 S F hF R hR
 let N:=rootCap R j+2
 let W:=4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)
 let V0:ℝ:=∑h:Fin (N+1),∑b:Fin (N+1),if Stable h.val b.val then |cuspVolume G h.val b.val| else 0
 have hV0:0≤V0:=by
   apply Finset.sum_nonneg
   intro h _
   apply Finset.sum_nonneg
   intro b _
   split_ifs
   · exact abs_nonneg _
   · exact le_rfl
 have hW:0≤W:=by dsimp [W];positivity
 have hSinh:0≤Real.sinh (R/2):=Real.sinh_nonneg_iff.mpr (by positivity)
 let B0:=2*Real.pi*(N:ℝ)+(N:ℝ)*W*Real.sinh (R/2)
 have hB0:0≤B0:=by dsimp [B0];positivity
 let C0:ℝ:=(M:ℝ)^j*B0*V0*Real.exp ((N:ℝ)*W/2)
 refine ⟨C0,by dsimp [C0];positivity,?_⟩
 intro h a k st hk hBudget x hx hxW f C hC hfC
 have hh:h≤N:=by dsimp [N];omega
 have hb:a+k≤N:=by dsimp [N];omega
 have hkn:k≤N:=by omega
 let hi:Fin (N+1):=⟨h,Nat.lt_succ_of_le hh⟩
 let bi:Fin (N+1):=⟨a+k,Nat.lt_succ_of_le hb⟩
 have hv:cuspVolume G h (a+k)≤V0:=by
   have h1:|cuspVolume G h (a+k)|≤
       ∑b:Fin (N+1),if Stable hi.val b.val then |cuspVolume G hi.val b.val| else 0:=by
     have ht:=Finset.single_le_sum
       (f:=fun b:Fin (N+1)=>if Stable hi.val b.val then |cuspVolume G hi.val b.val| else 0)
       (fun b _=>by split_ifs;exact abs_nonneg _;exact le_rfl) (Finset.mem_univ bi)
     have hst:Stable hi.val bi.val:=st
     rw [ite_eq_left hst] at ht
     exact ht
   have h2:(∑b:Fin (N+1),if Stable hi.val b.val then |cuspVolume G hi.val b.val| else 0)≤V0:=
     Finset.single_le_sum
       (f:=fun h:Fin (N+1)=>∑b:Fin (N+1),if Stable h.val b.val then |cuspVolume G h.val b.val| else 0)
       (fun h _=>Finset.sum_nonneg (fun b _=>by
         split_ifs;exact abs_nonneg _;exact le_rfl)) (Finset.mem_univ hi)
   exact (le_abs_self _).trans (h1.trans h2)
 have hperim:(∑i:Fin k,x i)≤(N:ℝ)*W:=by
   calc
    _≤∑_i:Fin k,W:=Finset.sum_le_sum (fun i _=>hxW i)
    _=(k:ℝ)*W:=by simp [nsmul_eq_mul]
    _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast hkn) hW
 have hLsum:(∑i:Fin (a+k),carrierBoundaryLengths a x i)=∑i:Fin k,x i:=by
   simp [carrierBoundaryLengths,Fin.sum_univ_add]
 have hUpper:=actual_stable_boundary_upper G h (a+k) st (by omega)
   (carrierBoundaryLengths a x) (carrier_lengths_nonnegative a x hx)
 rw [hLsum] at hUpper
 have hvUpper:wpVolume G h (a+k) (carrierBoundaryLengths a x)≤V0*Real.exp ((N:ℝ)*W/2):=
   hUpper.trans (mul_le_mul hv (Real.exp_le_exp.mpr (by linarith))
     (Real.exp_pos _).le hV0)
 have hNat:2*h+(a+k)≤N:=by dsimp [N];omega
 have hReal:2*(h:ℝ)+((a+k:ℕ):ℝ)≤(N:ℝ):=by exact_mod_cast hNat
 have hArea:2*Real.pi*(2*(h:ℝ)+((a+k:ℕ):ℝ)-2)≤2*Real.pi*(N:ℝ):=
   mul_le_mul_of_nonneg_left (by linarith) (by positivity)
 have hB:2*Real.pi*(2*(h:ℝ)+((a+k:ℕ):ℝ)-2)+(∑i,x i)*Real.sinh (R/2)≤B0:=
   add_le_add hArea (mul_le_mul_of_nonneg_right hperim hSinh)
 have hQ:1≤2*Real.pi^2:=by nlinarith [Real.pi_gt_three]
 have hPow:1≤(2*Real.pi^2)^(dimension h (a+k)):=one_le_pow₀ hQ
 have hNorm:|normalizedFunctional h a k (sourceWPIntegral F h a k st x hx R hR j hj f)|≤
     |sourceWPIntegral F h a k st x hx R hR j hj f|:=by
   unfold normalizedFunctional
   rw [abs_div,abs_of_nonneg (pow_nonneg (show 0≤2*Real.pi^2 by positivity) _)]
   exact div_le_self (abs_nonneg _) hPow
 have hPref:0≤(M:ℝ)^j*C:=mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hC
 have hVol:0≤wpVolume G h (a+k) (carrierBoundaryLengths a x):=ENNReal.toReal_nonneg
 calc
  _≤_:=hNorm
  _≤_ :=(hM h a k st x hx j hj f C hC hfC).2
  _≤((M:ℝ)^j*C*B0)*wpVolume G h (a+k) (carrierBoundaryLengths a x):=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB hPref) hVol
  _≤((M:ℝ)^j*C*B0)*(V0*Real.exp ((N:ℝ)*W/2)):=
    mul_le_mul_of_nonneg_left hvUpper (mul_nonneg hPref hB0)
  _=C0*C:=by dsimp [C0];ring

end WP.V5.ExteriorSeries
