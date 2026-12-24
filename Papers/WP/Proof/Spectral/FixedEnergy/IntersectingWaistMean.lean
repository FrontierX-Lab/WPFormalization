import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistRecording
import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierMarkedCount

/-! The deterministic bounded-multiplicity comparison for (V.3) uses the
same normalized marked-cut count as the estimate (S.12). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set Finset Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.Critical WP.Critical.PrimitivePacking
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.CarrierCount WP.V5.Spectral
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal Asymptotics _root_.Topology

/-- Finite carrier types of complexity at least two. -/
abbrev IntersectingCarrierType (M : ℕ) :=
  {ty : Fin (M+1) × Fin (M+1) × Fin (M+1) //
    2 ≤ carrierComplexity ty.1.val ty.2.1.val ty.2.2.val}

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
  (β : ∀ Y : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n Y).surface).group)

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)

abbrev TypedRootPool (M : ℕ) (W : ℝ) :=
  Σ t : IntersectingCarrierType M, Σ r : ↥(Finset.Icc 1 t.val.2.2.val),
    Σ σ : Window B r.val W,
      ↥(fixedTypeRoots (descriptor B hc l (β X) σ) t.val.1.val t.val.2.1.val t.val.2.2.val)

private theorem record_embedding_typed (L : ℝ) :
    ∃ f : IntersectingPantsRootRecord B hc (β X) L →
      TypedRootPool A T AC X β (Nat.ceil (2 * L / Real.pi) + 2) (4 * L), Function.Injective f := by
  let M := Nat.ceil (2 * L / Real.pi) + 2
  let f (a : IntersectingPantsRootRecord B hc (β X) L) :
      TypedRootPool A T AC X β M (4 * L) := by
    let D := descriptor B hc l (β X) a.window
    let Q := piece B hc l (β X) a.window a.vertex
    let h := D.genus a.vertex
    let c := CutGraphData.cuspCount D a.vertex
    let k := CutGraphData.degree D a.vertex
    let N := nativeTuple B hc l a.window
    let Ninj := nativeTuple_injective B hc l a.window
    let Nsimp := nativeTuple_simple B hc l a.window
    let Ndis := nativeTuple_disjoint B hc l a.window
    have hh : Q.model.genus = h := pieceAt_genus B hc l N Ninj Nsimp Ndis (β X) a.vertex
    have hc' : Q.model.cusps = c := pieceAt_cusps B hc l N Ninj Nsimp Ndis (β X) a.vertex
    have hk' : Q.model.boundaries = k := pieceAt_boundaries B hc l N Ninj Nsimp Ndis (β X) a.vertex
    have he := Q.model.euler_eq
    rw [hh,hc',hk'] at he
    have hEuler : Q.model.negativeEuler = carrierComplexity h c k := by
      unfold carrierComplexity
      omega
    have hUpper : Q.model.negativeEuler ≤ Nat.ceil (2 * L / Real.pi) := by
      exact_mod_cast a.complexity_upper.trans (Nat.le_ceil _)
    have hLower : 2 ≤ carrierComplexity h c k := hEuler ▸ a.complexity_lower
    have hbounds : h ≤ M ∧ c ≤ M ∧ k ≤ M := by dsimp [M]; omega
    let ty : IntersectingCarrierType M :=
      ⟨(⟨h,by omega⟩,⟨c,by omega⟩,⟨k,by omega⟩),hLower⟩
    let slots := fun e : Fin a.size =>
      (⟨(e,(a.star e).choose),(a.star e).choose_spec⟩ : {j : Fin a.size × Fin 2 // D.edgeVertex j = a.vertex})
    have hsize : a.size ≤ k := by
      have hsInj : Function.Injective slots := fun x y e => congrArg (fun p => p.val.1) e
      have hCard := Fintype.card_le_of_injective slots hsInj
      rwa [Fintype.card_fin] at hCard
    exact ⟨ty,⟨a.size,Finset.mem_Icc.mpr ⟨a.size_pos,hsize⟩⟩,a.window,
      ⟨a.vertex, (mem_fixedTypeRoots D h c k a.vertex).mpr ⟨rfl,rfl,rfl,a.star⟩⟩⟩
  let forget (p : TypedRootPool A T AC X β M (4 * L)) :
      Σ r : ℕ, Σ σ : Window B r (4 * L), Fin (descriptor B hc l (β X) σ).components :=
    ⟨p.2.1.val,p.2.2.1,p.2.2.2.val⟩
  have hforget (a : IntersectingPantsRootRecord B hc (β X) L) :
      forget (f a) = ⟨a.size,a.window,a.vertex⟩ := rfl
  refine ⟨f, ?_⟩
  intro a b he
  have h := congrArg forget he
  rw [hforget,hforget] at h
  cases a with
  | mk r hr hrM σ c hstar hl hu =>
    cases b with
    | mk s hs hsM τ d hstar' hl' hu' =>
      change (⟨r,σ,c⟩ : Σ j : ℕ, Σ ω : Window B j (4 * L),
        Fin (descriptor B hc l (β X) ω).components) = ⟨s,τ,d⟩ at h
      obtain ⟨hrs,hrest⟩ := Sigma.mk.inj_iff.mp h
      change r = s at hrs
      subst s
      have hrest' := eq_of_heq hrest
      obtain ⟨hστ,hcd⟩ := Sigma.mk.inj_iff.mp hrest'
      subst τ
      have hcd' := eq_of_heq hcd
      subst d
      rfl

/-- The actual typed pool makes the set of bounded native star records finite. -/
theorem intersecting_pants_root_records_finite (L : ℝ) :
    Finite (IntersectingPantsRootRecord B hc (β X) L) := by
  obtain ⟨emb,hEmb⟩ := record_embedding_typed A T AC X β L
  exact Finite.of_injective emb hEmb

/-- The factorial-corrected WP count controls all original typed roots at
the given physical window, independently of the finite type bound. -/
theorem actual_typed_root_pool_count_le (M : ℕ) (W : ℝ) :
    (Nat.card (TypedRootPool A T AC X β M W) : ℝ≥0∞) ≤
      (M.factorial : ℝ≥0∞) * ∑ t : IntersectingCarrierType M,
        actualFixedTypeMarkedCount A T AC.complete_domain β
          t.val.1.val t.val.2.1.val t.val.2.2.val W X := by
  let f (t : IntersectingCarrierType M) (r : ℕ) : ℝ≥0∞ :=
    ∑ σ : Window B r W,
      ((fixedTypeRoots (descriptor B hc l (β X) σ) t.val.1.val t.val.2.1.val t.val.2.2.val).card : ℝ≥0∞)
  have hcount :
      (Nat.card (TypedRootPool A T AC X β M W) : ℝ≥0∞) =
        ∑ t : IntersectingCarrierType M, ∑ r ∈ Finset.Icc 1 t.val.2.2.val, f t r := by
    rw [Nat.card_eq_fintype_card]
    simp only [TypedRootPool, Fintype.card_sigma, Fintype.card_coe, Nat.cast_sum]
    exact Finset.sum_congr rfl (fun t _ => Finset.sum_coe_sort _ (f t))
  rw [hcount,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t _
  unfold actualFixedTypeMarkedCount
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro r hr
  have hI : r ≤ M := (Finset.mem_Icc.mp hr).2.trans (Nat.lt_succ_iff.mp t.val.2.2.isLt)
  have hF : (r.factorial : ℝ≥0∞) ≤ (M.factorial : ℝ≥0∞) := by exact_mod_cast Nat.factorial_le hI
  have hF0 : (r.factorial : ℝ≥0∞) ≠ 0 := by positivity
  have hFn : (r.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hval : f t r =
      ∑ o : T.Orbit g n r, actualOrderedFixedTypeCount A AC.complete_domain (T.cut o)
        W β t.val.1.val t.val.2.1.val t.val.2.2.val X := by
    simpa only [f,tsum_fintype] using
      actual_fixed_type_window_count_catalogue_at_original_lift A T AC.complete_domain β (r:=r) W
        t.val.1.val t.val.2.1.val t.val.2.2.val X
  rw [←hval, ←mul_assoc]
  have hfcl : (r.factorial : ℝ≥0∞) * (r.factorial : ℝ≥0∞)⁻¹ = 1 := ENNReal.mul_inv_cancel hF0 hFn
  calc
    _ = ((r.factorial : ℝ≥0∞) * (r.factorial : ℝ≥0∞)⁻¹) * f t r := by rw [hfcl,one_mul]
    _ ≤ _ := mul_le_mul' (mul_le_mul' hF le_rfl) le_rfl

/-- All original ordered marked windows together are bounded by the
finite sum of the original fixed-type marked counts. The factorial compensates
for the edge order, uniformly over the bounded carrier types. -/
theorem intersecting_pants_root_record_count_le (L : ℝ) :
    let M := Nat.ceil (2 * L / Real.pi) + 2
    (Nat.card (IntersectingPantsRootRecord B hc (β X) L) : ℝ≥0∞) ≤
      (M.factorial : ℝ≥0∞) * ∑ t : IntersectingCarrierType M,
        actualFixedTypeMarkedCount A T AC.complete_domain β
          t.val.1.val t.val.2.1.val t.val.2.2.val (4 * L) X := by
  let M := Nat.ceil (2 * L / Real.pi) + 2
  obtain ⟨emb,hEmb⟩ := record_embedding_typed A T AC X β L
  have hCard := Nat.card_le_card_of_injective emb hEmb
  exact (Nat.cast_le.mpr hCard).trans (actual_typed_root_pool_count_le A T AC X β M (4 * L))

set_option linter.style.haveILetI false in
include Cuts in
/-- The actual intersecting ordered waist count has the required pointwise
bounded-multiplicity majorant by original fixed-type marked cuts. -/
theorem actual_intersecting_pants_pair_count_le
    (BG : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (L : ℝ) (hg : Nat.ceil (2 * L / Real.pi) + 3 ≤ g) :
    let M := Nat.ceil (2 * L / Real.pi) + 2
    let C := (primitiveCountBound (4 * Real.pi * (2 * L / Real.pi)) L) ^ 2 * M.factorial
    (Nat.card (IntersectingPantsPair T X L) : ℝ≥0∞) ≤
      (C : ℝ≥0∞) * ∑ t : IntersectingCarrierType M,
        actualFixedTypeMarkedCount A T AC.complete_domain β
          t.val.1.val t.val.2.1.val t.val.2.2.val (4 * L) X := by
  let K := (primitiveCountBound (4 * Real.pi * (2 * L / Real.pi)) L) ^ 2
  let R := IntersectingPantsRootRecord B hc (β X) L
  let I := IntersectingPantsPair T X L
  obtain ⟨emb,hEmb⟩ := record_embedding_typed A T AC X β L
  letI : Finite R := Finite.of_injective emb hEmb
  letI : Fintype R := Fintype.ofFinite R
  letI : Fintype I := Fintype.ofFinite I
  obtain ⟨f,hf⟩ := actual_intersecting_pants_bounded_multiplicity A T AC Cuts X (β X) BG L hg
  have hI : Nat.card I ≤ K * Nat.card R := by
    have hCard := Fintype.card_congr (Equiv.sigmaFiberEquiv f)
    rw [Fintype.card_sigma] at hCard
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ←hCard]
    calc
      _ ≤ ∑ _a : R, K := Finset.sum_le_sum (fun a _ => by
        rw [←Nat.card_eq_fintype_card]
        exact hf a)
      _ = _ := by simp [mul_comm]
  calc
    (Nat.card I : ℝ≥0∞) ≤ (K : ℝ≥0∞) * (Nat.card R : ℝ≥0∞) := by exact_mod_cast hI
    _ ≤ _ := by
      simpa only [K,Nat.cast_mul,mul_assoc] using
        mul_le_mul' (show (K : ℝ≥0∞) ≤ K from le_rfl)
          (intersecting_pants_root_record_count_le A T AC X β L)

open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut

variable {SB : SourceBundle A AC.complete_domain} (W₀ : ClassicalWPSource SB)
  (S₀ : ClassicalBorderedSlices W₀)

include S₀ in
theorem actual_fixed_type_marked_count_measurable (hs : WP.Stable g n)
    (hlabel : SourceLabelsAgree A AC.complete_domain β W₀ hs)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (h a k : ℕ) (L : ℝ) :
    Measurable (actualFixedTypeMarkedCount A T AC.complete_domain β h a k L) := by
  unfold actualFixedTypeMarkedCount
  apply Finset.measurable_sum _ (fun r _ => Measurable.const_mul ?_ _)
  exact Finset.measurable_sum _ (fun o _ =>
    (actual_ordered_fixed_type_count_wp_integral_at_original_lift A AC.complete_domain (T.cut o) L β W₀ S₀
      (T.cut_stable o) h a k hs hlabel h11 h20 (T.cut_connected o) (T.cut_euler o)).1)

include S₀ in
/-- A fixed weighted sum of actual marked carriers of complexity at least
two controls expectations at the (o(n^2/g)) scale. -/
theorem sublinear_typed_root_pool_majorant_isLittleO
    {ι : Type*} {l₀ : Filter ι} (gs ns : ι → ℕ)
    (hg : Tendsto gs l₀ atTop) (hn : Tendsto ns l₀ atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) l₀ (𝓝 0))
    (b : ∀ i (Y : G.Moduli (gs i) (ns i) (fun _ => 0)),
      Fin (ns i) ≃ ParabolicCuspClass (chosenSourceLift (A.model (gs i) (ns i) Y).surface).group)
    (hLabels : ∀ i hs, SourceLabelsAgree A AC.complete_domain (b i) W₀ hs)
    (M : ℕ) (W : ℝ) (hW : 0 ≤ W) (C : ℕ)
    (f : ∀ i, G.Moduli (gs i) (ns i) (fun _ => 0) → ℝ≥0∞)
    (hmajor : ∀ᶠ i in l₀, ∀ Y, f i Y ≤ (C : ℝ≥0∞) *
      ∑ t : IntersectingCarrierType M,
        actualFixedTypeMarkedCount A T AC.complete_domain (b i)
          t.val.1.val t.val.2.1.val t.val.2.2.val W Y) :
    (∀ᶠ i in l₀, (∫⁻ Y, f i Y ∂wpProbability G (gs i) (ns i)) ≠ ⊤) ∧
    ((fun i => (∫⁻ Y, f i Y ∂wpProbability G (gs i) (ns i)).toReal)
      =o[l₀] (fun i => (ns i : ℝ) ^ 2 / (gs i : ℝ))) := by
  let d (i : ι) : ℝ := (ns i : ℝ) ^ 2 / gs i
  let ρ (i : ι) : ℝ := (ns i : ℝ) / gs i
  let e (i : ι) : ℝ≥0∞ :=
    ∫⁻ Y, f i Y ∂wpProbability G (gs i) (ns i)
  let mark (i : ι) (t : IntersectingCarrierType M) :=
    actualFixedTypeMarkedCount A T AC.complete_domain (b i)
      t.val.1.val t.val.2.1.val t.val.2.2.val W
  have hst (i : ι) (hi : 3 ≤ gs i) : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
  have hEach (t : IntersectingCarrierType M) :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ i in l₀,
        (∫⁻ Y, mark i t Y ∂wpProbability G (gs i) (ns i)) ≤ ENNReal.ofReal (K * (d i * ρ i)) := by
    let h := t.val.1.val
    let a := t.val.2.1.val
    let k := t.val.2.2.val
    let m := carrierComplexity h a k
    have hm : 2 ≤ m := t.property
    have hs : WP.Stable h (a+k) := by unfold WP.Stable; dsimp [m,carrierComplexity] at hm; omega
    obtain ⟨J,K,n₀,hJ,hK,_,hbound⟩ :=
      sublinear_fixed_type_marked_expected_count_bound_at_original_lift A T AC.complete_domain W₀ S₀
        hs (show 1 ≤ m by omega) W hW
    refine ⟨K,hK,?_⟩
    filter_upwards [eventually_fixed_carrier_budget gs ns hg hd J (by linarith) ((m+m)^2),
      hn.eventually_ge_atTop n₀, hg.eventually_ge_atTop 3,
      hd.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with i hi hni hgi hρ
    refine (hbound (gs i) (ns i) (hst i hgi) (b i) (hLabels i _) hni hi).trans ?_
    have hp : ρ i ^ (m-1) ≤ ρ i := by
      have hρ0 : 0 ≤ ρ i := by dsimp [ρ]; positivity
      have hρ1 : ρ i ≤ 1 := le_of_lt hρ
      have hh := pow_le_pow_of_le_one hρ0 hρ1 (show 1 ≤ m-1 by omega)
      simpa only [pow_one] using hh
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (by positivity)) hK)
  choose K hK hbound using hEach
  let total : ℝ := (C : ℝ) * ∑ t, K t
  have hTotal : 0 ≤ total := by
    apply mul_nonneg (Nat.cast_nonneg C)
    exact Finset.sum_nonneg (fun i _ => hK i)
  have hFin : ∀ᶠ i in l₀, e i ≤ ENNReal.ofReal (total * (d i * ρ i)) := by
    filter_upwards [eventually_all.mpr hbound, hg.eventually_ge_atTop 3, hmajor] with i hib hgi hmi
    have hm (t : IntersectingCarrierType M) : Measurable (mark i t) :=
      actual_fixed_type_marked_count_measurable A T AC (b i) W₀ S₀ (hst i hgi) (hLabels i _)
        (by intro he; have h := congrArg Prod.fst he; omega)
        (by intro he; have h := congrArg Prod.fst he; omega) _ _ _ _
    have hint : e i ≤ (C : ℝ≥0∞) * ∑ t, ∫⁻ Y, mark i t Y ∂wpProbability G (gs i) (ns i) := by
      calc
        e i ≤ ∫⁻ Y, (C : ℝ≥0∞) * ∑ t, mark i t Y ∂wpProbability G (gs i) (ns i) :=
          lintegral_mono hmi
        _ = _ := by
          rw [lintegral_const_mul _ (Finset.measurable_sum _ (fun t _ => hm t)),
            lintegral_finsetSum _ (fun t _ => hm t)]
    have hScale : 0 ≤ d i * ρ i := by dsimp [d,ρ]; positivity
    have hSum :
        (∑ t : IntersectingCarrierType M, ∫⁻ Y, mark i t Y ∂wpProbability G (gs i) (ns i)) ≤
          ∑ t : IntersectingCarrierType M, ENNReal.ofReal (K t * (d i * ρ i)) :=
      Finset.sum_le_sum (fun t _ => hib t)
    refine hint.trans ((mul_le_mul' (le_refl (C : ℝ≥0∞)) hSum).trans_eq ?_)
    rw [←ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (hK t) hScale),
      ←Finset.sum_mul, ←ENNReal.ofReal_natCast, ←ENNReal.ofReal_mul (Nat.cast_nonneg C)]
    unfold total
    ring_nf
  have htop : ∀ᶠ i in l₀, e i ≠ ⊤ :=
    hFin.mono fun _ hi => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hi
  refine ⟨htop,?_⟩
  have ho : (fun i => total * (d i * ρ i)) =o[l₀] d := by
    have hs := WP.V5.RootFunctional.sublinear_fixed_carrier_scale_isLittleO gs ns 2 le_rfl hd
    simpa only [d,ρ,show (2:ℕ)-1=1 by decide,pow_one] using hs.const_mul_left total
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO ho
  filter_upwards [hFin,htop] with i hi hitop
  have hScale : 0 ≤ total * (d i * ρ i) := by dsimp [d,ρ]; positivity
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg hScale, one_mul,
    ←ENNReal.toReal_ofReal hScale]
  exact (ENNReal.toReal_le_toReal hitop ENNReal.ofReal_ne_top).mpr hi

include S₀ in
/-- A fixed weighted sum of actual marked carriers of complexity at least
two controls expectations at the (o(n^2/g)) scale. -/
theorem sublinear_marked_carrier_majorant_isLittleO
    {ι : Type*} {l₀ : Filter ι} (gs ns : ι → ℕ)
    (hg : Tendsto gs l₀ atTop) (hn : Tendsto ns l₀ atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) l₀ (𝓝 0))
    (b : ∀ i (Y : G.Moduli (gs i) (ns i) (fun _ => 0)),
      Fin (ns i) ≃ ParabolicCuspClass (chosenSourceLift (A.model (gs i) (ns i) Y).surface).group)
    (hLabels : ∀ i hs, SourceLabelsAgree A AC.complete_domain (b i) W₀ hs)
    (L : ℝ) (hL : 0 ≤ L) (C : ℕ)
    (f : ∀ i, G.Moduli (gs i) (ns i) (fun _ => 0) → ℝ≥0∞)
    (hmajor : ∀ᶠ i in l₀, ∀ Y, f i Y ≤ (C : ℝ≥0∞) *
      ∑ t : IntersectingCarrierType (Nat.ceil (2 * L / Real.pi) + 2),
        actualFixedTypeMarkedCount A T AC.complete_domain (b i)
          t.val.1.val t.val.2.1.val t.val.2.2.val (4 * L) Y) :
    (∀ᶠ i in l₀, (∫⁻ Y, f i Y ∂wpProbability G (gs i) (ns i)) ≠ ⊤) ∧
    ((fun i => (∫⁻ Y, f i Y ∂wpProbability G (gs i) (ns i)).toReal)
      =o[l₀] (fun i => (ns i : ℝ) ^ 2 / (gs i : ℝ))) := by
  exact sublinear_typed_root_pool_majorant_isLittleO A T AC W₀ S₀ gs ns hg hn hd b hLabels
    (Nat.ceil (2 * L / Real.pi) + 2) (4 * L) (by positivity) C f hmajor

include Cuts S₀ in
/-- The literal expected count of intersecting ordered two-cusp pants
pairs is finite eventually and is little-o of the microscopic scale.
The proof uses (S.12) on every fixed type and the verified multiplicity
of the same physical marked cut. -/
theorem sublinear_intersecting_pants_expected_count_isLittleO
    (BG : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    {ι : Type*} {l₀ : Filter ι} (gs ns : ι → ℕ)
    (hg : Tendsto gs l₀ atTop) (hn : Tendsto ns l₀ atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) l₀ (𝓝 0))
    (b : ∀ i (Y : G.Moduli (gs i) (ns i) (fun _ => 0)),
      Fin (ns i) ≃ ParabolicCuspClass (chosenSourceLift (A.model (gs i) (ns i) Y).surface).group)
    (hLabels : ∀ i hs, SourceLabelsAgree A AC.complete_domain (b i) W₀ hs)
    (L : ℝ) (hL : 0 ≤ L) :
    (∀ᶠ i in l₀, (∫⁻ Y : G.Moduli (gs i) (ns i) (fun _ => 0),
      (Nat.card (IntersectingPantsPair T Y L) : ℝ≥0∞) ∂wpProbability G (gs i) (ns i)) ≠ ⊤) ∧
    ((fun i => (∫⁻ Y : G.Moduli (gs i) (ns i) (fun _ => 0),
      (Nat.card (IntersectingPantsPair T Y L) : ℝ≥0∞) ∂wpProbability G (gs i) (ns i)).toReal)
      =o[l₀] (fun i => (ns i : ℝ) ^ 2 / (gs i : ℝ))) := by
  let M := Nat.ceil (2 * L / Real.pi) + 2
  let C := (primitiveCountBound (4 * Real.pi * (2 * L / Real.pi)) L) ^ 2 * M.factorial
  apply sublinear_marked_carrier_majorant_isLittleO A T AC W₀ S₀ gs ns hg hn hd b hLabels L hL C
  filter_upwards [hg.eventually_ge_atTop (Nat.ceil (2 * L / Real.pi) + 3)] with i hi Y
  exact actual_intersecting_pants_pair_count_le A T AC Cuts Y (b i) BG L hi

end WP.V5.Stage1.FixedEnergy
