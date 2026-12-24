import Papers.WP.Proof.Combinatorics.SpherePhysicalEndpoint.Model

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000
open scoped BigOperators Classical Topology
universe u v
namespace WP.V5.SpherePhysical
open Set Filter WP WP.External WP.Critical WP.V5.Stage1
open WP.V5.Stage1.ProfileCover WP.V5.Stage1.RootedGenus WP.V5.Stage1.SkeletonSeries WP.V5.Stage1.LeadingCandidates
open WP.V5.Stage1.LeadingCompact WP.V5.Stage1.ProfileNonleading WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ProfilePower
open WP.V5.SphereRoots WP.V5.SphereInherited WP.V5.SphereProfile WP.V5.SphereCap WP.V5.Local.SphereFamily

lemma sphere_seam_outside_degree_one {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)
 (U:Finset (Fin q))(hc:U.card=2)(hEuler:r+1=q)
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (hSigma:(S.emptyCuspData.internalEdges U).card=1)(i:Fin q)(hi:i∉U):S.degree i=1:=by
 have hCounts:=actual_sphere_profile_counts S hS U (Or.inr hc) hCover hEuler
 change (stableOutside S U (fun _=>0)).card=0∧
  (twoCaps S U (fun _=>0)).card+(S.emptyCuspData.internalEdges U).card+1=U.card at hCounts
 have hTwo:(twoCaps S U (fun _=>0)).card=0:=by omega
 have hiOut:i∈Finset.univ\U:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
 have hPos:=outside_slot_positive S.emptyCuspData U (Finset.card_pos.mp (show 0<U.card by omega)) hS i hiOut
 rw [←degree_eq_slotCount S i] at hPos
 have hBound:=sphere_outside_degree_le_two S hS U (Or.inr hc) hCover hEuler i hi
 have hNe:S.degree i≠2:=by
  intro hd
  have hm:i∈twoCaps S U (fun _=>0):=by
   rw [twoCaps_eq_capSet]
   exact Finset.mem_filter.mpr ⟨hiOut,rfl,hd⟩
  rw [Finset.card_eq_zero.mp hTwo] at hm
  exact Finset.notMem_empty i hm
 omega

/-- The original two-root sphere seam case is genuinely o(n^2), hence
has the SAME zero criticalModel. The extra 1/n is proved from the first
U.5 endpoint formula; it is not inferred from a sphere FS rate. -/
theorem actual_sphere_two_root_seam_uniform (P:PsiTheory)(G:WeilPeterssonGeometry.{u,v} P)
 {r q:ℕ}(S:CutSkeleton r q)(hS:S.Connected)(U:Finset (Fin q))(hc:U.card=2)
 (h d:Fin q→ℕ)(hZero:∀i∈U,h i=0)(hEuler:r+1=q)
 (hRoot:∀i∈U,Stable (h i) (S.degree i+d i))
 (hCover:∀e:Fin r,S.edgeVertex (e,0)∈U∨S.edgeVertex (e,1)∈U)
 (hSigma:(S.emptyCuspData.internalEdges U).card=1)(L0:ℝ)(hL0:0≤L0):
 TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>
  (jointKernel P G S U h d 0 n x/cuspVolume G 0 n)/(n:ℝ)^U.card)
  (criticalModel P G S U h d) atTop {x|∀e,x e∈Icc (0:ℝ) L0}:=by
 let b:ℕ:=(Finset.univ\U).card
 let V:Fin b→Fin q:=fun j=>(outsideEnum U j).val
 have hDegree:∀j:Fin b,S.degree (V j)=1:=fun j=>
  sphere_seam_outside_degree_one S hS U hc hEuler hCover hSigma (V j)
   (Finset.mem_sdiff.mp (outsideEnum U j).property).2
 let L:=fun (x:Fin r→ℝ)(j:Fin b)(_:Fin 1)=>physicalLengths S x (V j) ⟨0,by rw [hDegree j];omega⟩
 let ell:=fun x:Fin r→ℝ=>xCritical^(((∑i∈U,d i):ℤ)-1)*
  (∑i:Fin b,(∏t,boundaryFactor y₀ (L x i t))*
    (∏j∈Finset.univ.erase i,singleBoundaryValue P G 0 1 (L x j) xCritical))
 let A:Set (Fin r→ℝ):={x|∀e,x e∈Icc (0:ℝ) L0}
 let F:=fun (n:ℕ)(x:Fin r→ℝ)=>PowerSeries.coeff (n-∑i∈U,d i)
   (∏j:Fin b,boundarySeries P G 0 1 (L x j))/realCoeff (iteratedDeriv 1 (Phi P 0)) (n-1)
 have hSeries:∀x:Fin r→ℝ,
  (∏v∈Finset.univ\U,boundarySeries P G 0 (S.degree v) (physicalLengths S x v))=
   ∏j:Fin b,boundarySeries P G 0 1 (L x j):=by
  intro x
  rw [←prod_outside]
  apply Finset.prod_congr rfl
  intro j _
  exact boundary_series_one_slot P G _ (hDegree j) _
 have ht:TendstoUniformlyOn F ell atTop A:=by
  intro W hW
  filter_upwards [(actual_shifted_sphere_product_uniform P G (∑i∈U,d i) b L0 hL0) W hW] with n hn
  intro x hx
  simpa only [ell,F,Nat.cast_sum] using hn (L x) (fun _ _=>hx _)
 obtain ⟨D,hD,hBound⟩:=sphere_product_endpoint_box_bound P G b L0 hL0
 have hEll:∀x∈A,|ell x|≤|xCritical^(((∑i∈U,d i):ℤ)-1)| *D:=by
  intro x hx
  dsimp only [ell]
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hBound (L x) (fun _ _=>hx _)) (abs_nonneg _)
 have hDecay:Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0):=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
 have hZeroLim:TendstoUniformlyOn (fun n:ℕ=>fun x:Fin r→ℝ=>F n x*(n:ℝ)⁻¹)
  (fun _=>0) atTop A:=by
  simpa only [mul_zero] using uniform_mul_scalar A F ell (fun n:ℕ=>(n:ℝ)⁻¹) 0
   (|xCritical^(((∑i∈U,d i):ℤ)-1)| *D) (mul_nonneg (abs_nonneg _) hD) hEll ht hDecay
 have hMul:=uniform_mul_actual_root_volume P G S U h d hRoot L0 hL0 _ _ hZeroLim
 have hRoots:leadingCandidates S U h=∅:=by
  rw [sphere_critical_candidates S hS U (Or.inr hc) h hZero hEuler hCover]
  exact ite_eq_right (by omega)
 have hFinal:=hMul.congr_right (g:=criticalModel P G S U h d) (fun x _=>by
  simp only [mul_zero,criticalModel,hRoots,Finset.sum_empty])
 apply hFinal.congr
 filter_upwards [eventually_ge_atTop (max (∑i∈U,d i) 3)] with n hLarge
 intro x hx
 dsimp only
 rw [actual_sphere_physical_identity P G S hS U (by omega) h d hZero hEuler hRoot n
  ((le_max_right _ _).trans hLarge) ((le_max_left _ _).trans hLarge) x (fun e=>(hx e).1),
  hc,show 2-1=1 from rfl,pow_one,hSeries]
 dsimp only [F]
 ring

end WP.V5.SpherePhysical
