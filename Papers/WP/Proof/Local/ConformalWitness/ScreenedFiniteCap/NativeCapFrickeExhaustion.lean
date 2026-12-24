import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalNativeNearCapOmission
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.PhysicalCapCutoffExhaustion
import Papers.WP.Proof.Local.ConformalWitness.FiniteCuspCap.NativeMixedCap

/-! Literal fixed-type cap families on the limiting planar surface enter
its nested intrinsic Fricke screens. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

open Set Filter
open scoped Classical UpperHalfPlane MatrixGroups ENNReal
universe v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BasedCarrier
open WP.Topology.StandardOrientable WP.V5.Local.ConformalWitness.FiniteCuspCap

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)
  {j : ℕ} (hsCap : WP.Stable 0 (j+3))

local notation "R" => ClassicalWPTypeSource.referencePeripheral (W₀.typeData 0 (j+3) hsCap)
local notation "Z" => oneWaistFace (j+2)

theorem groupInIntrinsicFrickeScreen_mono {Q : CofiniteSurfaceGroup} {k : ℕ}
    (S : PeripheralSystem Q.val k) (Y : Set (Fin k)) {σ τ : Set (TotalModuli S Y)}
    (h : σ ⊆ τ) (Γ : SurfaceGroup) :
    groupInIntrinsicFrickeScreen S Y σ Γ → groupInIntrinsicFrickeScreen S Y τ Γ := by
  rintro (⟨ρ,hρ,hG⟩ | ⟨ρ,hρ,hG⟩)
  · exact Or.inl ⟨ρ,h hρ,hG⟩
  · exact Or.inr ⟨ρ,h hρ,hG⟩

private theorem actual_planar_cap_eventually_in_fricke_screen
    (p : WaistSideRoot) (l : SL2Lift (Deck p.val.1.1))
    (hInfinite : area p.val.1.1 univ = ⊤)
    (hPlan : ∀ (K : Set (OrbitSurface p.val.1.1)), IsCompact K → ∀ (D : Set K) (g m : ℕ),
      Nonempty (PairModel K D g m) → g = 0)
    (hPrim : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hSimple : hasSimpleWaistTrace p.val.1.1 p.val.1.2)
    (hArea : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 = ENNReal.ofReal (2*Real.pi*((j : ℝ)+1)))
    (σ : ℕ → Set (TotalModuli R Z)) (hMono : Monotone σ) (hExhaust : (⋃ i, σ i) = univ) :
    ∀ᶠ i in atTop, groupInIntrinsicFrickeScreen R Z (σ i) (waistSideGroup p) := by
  obtain ⟨k,hSt,hK,hAreaK,_,_,_,ρ,hρ,_⟩ := native_finite_planar_cap_wp_fricke_point W₀ p l hPrim hSimple
    hInfinite (hArea.trans_ne ENNReal.ofReal_ne_top) hPlan
  have hK' : k = j+2 := by
    have hKReal : (2 : ℝ) ≤ k := by exact_mod_cast hK
    have hVal := (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (by positivity) (by linarith : 0 ≤ (k : ℝ)-1))
      (by positivity)).mp (hAreaK.symm.trans hArea)
    have he := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hVal
    exact_mod_cast (show (k : ℝ) = (j : ℝ)+2 by linarith)
  subst k
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show (Quot.mk _ ρ : TotalModuli R Z) ∈ ⋃ i, σ i from
    hExhaust.symm ▸ mem_univ _)
  filter_upwards [eventually_ge_atTop i] with n hn
  exact Or.inl ⟨ρ,hMono hn hi,hρ⟩

/-- With the original unbounded planar geometry, every finite family of
nearby native caps enters a nested compact Fricke screen. -/
theorem native_nearby_cap_count_eq_sup_compact_fricke
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (hInfinite : area Γ univ = ⊤)
    (hPlan : ∀ (K : Set (OrbitSurface Γ)), IsCompact K → ∀ (D : Set K) (g m : ℕ),
      Nonempty (PairModel K D g m) → g = 0)
    (σ : ℕ → Set (TotalModuli R Z)) (hMono : Monotone σ) (hExhaust : (⋃ i, σ i) = univ)
    (d L r : ℝ) :
    nativeNearbyCapCount (fun _ => True) j d L r Γ =
      ⨆ i, nativeNearbyCapCount (groupInIntrinsicFrickeScreen R Z (σ i)) j d L r Γ := by
  apply le_antisymm
  · unfold nativeNearbyCapCount
    apply iSup_le
    intro m
    split_ifs with hm
    · obtain ⟨a,ha,hDistinct⟩ := hm
      have hEach (q : Fin m) : ∀ᶠ i in atTop,
          nativeNearbyCapWaist (groupInIntrinsicFrickeScreen R Z (σ i)) j d L r Γ (a q) := by
        obtain ⟨hNear,x,p,hp,hPrim,hS,hSep,hLen,hC,hArea,_⟩ := ha q
        have hG : p.val.1.1 = Γ := congrArg Prod.fst (congrArg Prod.fst hp)
        let lp : SL2Lift (Deck p.val.1.1) := hG.symm ▸ l
        filter_upwards [actual_planar_cap_eventually_in_fricke_screen W₀ hsCap p lp
          (hG.symm ▸ hInfinite) (hG.symm ▸ hPlan) hPrim hS hArea σ hMono hExhaust] with i hi
        exact ⟨hNear,x,p,hp,hPrim,hS,hSep,hLen,hC,hArea,hi⟩
      obtain ⟨i,hi⟩ := Filter.Eventually.exists (Filter.eventually_all.mpr hEach)
      apply le_iSup_of_le i
      apply le_iSup_of_le m
      rw [ite_eq_left ⟨a,hi,hDistinct⟩]
    · exact zero_le
  · apply iSup_le
    intro i
    exact (nativeNearbyCapCount_screen_bounds (groupInIntrinsicFrickeScreen R Z (σ i)) j d L r Γ).1

/-- Avoiding the actual deep part persists when the depth cutoff is moved
farther into its same normalized cusp. -/
theorem not_waistSideDeepCusp_mono {t t' : ℝ} (hDepth : t ≤ t') (p : WaistSideRoot)
    (h : ¬waistSideDeepCusp p t) : ¬waistSideDeepCusp p t' := by
  rintro ⟨a,ha,ha1,hAx,hDist⟩
  apply h
  refine ⟨a,ha,ha1,hAx,hDist.trans_le ?_⟩
  gcongr

/-- The same original interior rooted cap counts are exhausted by the
compact Fricke screens and the actual increasing cusp depths. -/
theorem native_cap_root_count_eq_sup_compact_fricke_depth
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (hInfinite : area Γ univ = ⊤)
    (hPlan : ∀ (K : Set (OrbitSurface Γ)), IsCompact K → ∀ (D : Set K) (g m : ℕ),
      Nonempty (PairModel K D g m) → g = 0)
    (σ : ℕ → Set (TotalModuli R Z)) (hMono : Monotone σ) (hExhaust : (⋃ i, σ i) = univ)
    (d L : ℝ) :
    nativeOpenCapRootCount (fun _ => True) j d L Γ =
      ⨆ i : ℕ, nativeOpenCapRootCount (fun p =>
        groupInIntrinsicFrickeScreen R Z (σ i) (waistSideGroup p) ∧ ¬waistSideDeepCusp p (i : ℝ)) j d L Γ := by
  let A₀ (i : ℕ) (p : WaistSideRoot) :=
    groupInIntrinsicFrickeScreen R Z (σ i) (waistSideGroup p) ∧ ¬waistSideDeepCusp p (i : ℝ)
  change nativeOpenCapRootCount (fun _ => True) j d L Γ = ⨆ i, nativeOpenCapRootCount (A₀ i) j d L Γ
  apply le_antisymm
  · unfold nativeOpenCapRootCount
    apply iSup_le
    intro m
    split_ifs with hm
    · obtain ⟨a,ha,hDistinct⟩ := hm
      have hEach (q : Fin m) : ∀ᶠ i in atTop, nativeOpenCapRootWaist (A₀ i) j d L Γ (a q) := by
        obtain ⟨p,hp,hPrim,hS,hSep,hLen,hC,hArea,_⟩ := ha q
        have hG : p.val.1.1 = Γ := congrArg Prod.fst (congrArg Prod.fst hp)
        let lp : SL2Lift (Deck p.val.1.1) := hG.symm ▸ l
        let lSide := WP.V5.Stage1.CoherentLift.classicalLift (waistSideGroup p).val.group (waistSideGroup p).property.2
        filter_upwards [actual_planar_cap_eventually_in_fricke_screen W₀ hsCap p lp
          (hG.symm ▸ hInfinite) (hG.symm ▸ hPlan) hPrim hS hArea σ hMono hExhaust,
          eventually_not_groupDeepCusp (waistSideGroup p) lSide p.val.2] with i hi hDepth
        exact ⟨p,hp,hPrim,hS,hSep,hLen,hC,hArea,hi,hDepth⟩
      obtain ⟨i,hi⟩ := Filter.Eventually.exists (Filter.eventually_all.mpr hEach)
      apply le_iSup_of_le i
      apply le_iSup_of_le m
      rw [ite_eq_left ⟨a,hi,hDistinct⟩]
    · exact zero_le
  · apply iSup_le
    intro i
    exact (nativeOpenCapRootCount_screen_bounds (A₀ i) j d L Γ).1

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
