import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite labelled point motion with compact support in an open disk.
The boundary and a neighbourhood of every protected point are fixed. -/

noncomputable section

set_option autoImplicit false
open Filter Function Metric Set
open scoped NNReal Topology

namespace WP.Topology.PlanarMarkedPointMotion

private theorem exists_ball_supported_move (a b : ℂ) (r : ℝ) (hr : 0 < r)
    (hab : dist b a < r) :
    ∃ e : ℂ ≃ₜ ℂ, e a = b ∧ EqOn e id (ball a r)ᶜ := by
  let v : ℂ := r⁻¹ • (b - a)
  let k : ℝ≥0 := ⟨‖v‖, norm_nonneg _⟩
  let η (x : ℂ) := max 0 (r - dist x a)
  let g (x : ℂ) := η x • v
  let f (x : ℂ) := x + g x
  have hDistance : LipschitzWith 1 (fun x : ℂ => r - dist x a) := by
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq, show (r - dist x a) - (r - dist y a) = dist y a - dist x a by linarith,
      abs_sub_comm, ← Real.dist_eq]
    simpa only [NNReal.coe_one, one_mul] using (LipschitzWith.dist_left a).dist_le_mul x y
  have hη : LipschitzWith 1 η := hDistance.const_max 0
  have hg : LipschitzWith k g := LipschitzWith.of_dist_le_mul fun x y => by
    calc
      dist (g x) (g y) = dist (η x) (η y) * ‖v‖ := by
        dsimp only [g]
        rw [dist_eq_norm, ← sub_smul, norm_smul, Real.dist_eq, Real.norm_eq_abs]
      _ ≤ dist x y * ‖v‖ := mul_le_mul_of_nonneg_right
        (by simpa only [NNReal.coe_one, one_mul] using hη.dist_le_mul x y) (norm_nonneg _)
      _ = k * dist x y := mul_comm _ _
  have hk : k < 1 := by
    change ‖r⁻¹ • (b - a)‖ < 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm]
    rw [← div_eq_inv_mul, div_lt_one hr]
    exact hab
  have hδ : 0 < 1 - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hk)
  have hAnti : AntilipschitzWith (((1 - (k : ℝ))⁻¹).toNNReal) f :=
    AntilipschitzWith.of_le_mul_dist fun x y => by
      have he : x - y = (f x - f y) + (g y - g x) := by dsimp [f]; abel
      have ht : dist x y ≤ dist (f x) (f y) + dist (g x) (g y) := by
        rw [dist_eq_norm, he, dist_eq_norm, dist_comm (g x), dist_eq_norm]
        exact norm_add_le _ _
      have hb := hg.dist_le_mul x y
      rw [Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le), ← div_eq_inv_mul]
      apply (le_div_iff₀ hδ).mpr
      linarith
  have hSurj : Surjective f := by
    intro y
    let T (x : ℂ) := y - g x
    have hT : ContractingWith k T := ⟨hk, LipschitzWith.of_dist_le_mul fun x z => by
      have he : T x - T z = g z - g x := by dsimp [T]; abel
      simpa only [dist_eq_norm, he, norm_sub_rev (g z) (g x)] using hg.dist_le_mul x z⟩
    let x := ContractingWith.fixedPoint T hT
    have hx : y - g x = x := hT.fixedPoint_isFixedPt
    exact ⟨x, (sub_eq_iff_eq_add.mp hx).symm⟩
  let e := (hAnti.isEmbedding (continuous_id.add hg.continuous)).toHomeomorphOfSurjective hSurj
  refine ⟨e, ?_, ?_⟩
  · change a + max 0 (r - dist a a) • (r⁻¹ • (b - a)) = b
    rw [dist_self, sub_zero, max_eq_right hr.le, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    abel
  · intro z hz
    have hz' : r ≤ dist z a := le_of_not_gt hz
    change z + max 0 (r - dist z a) • v = z
    rw [max_eq_left (sub_nonpos.mpr hz'), zero_smul, add_zero]

private def Within (U : Set ℂ) (e : ℂ ≃ₜ ℂ) : Prop :=
  ∃ K : Set ℂ, IsCompact K ∧ K ⊆ U ∧ EqOn e id Kᶜ

private theorem within_refl (U : Set ℂ) : Within U (Homeomorph.refl ℂ) :=
  ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩

private theorem Within.symm {U : Set ℂ} {e : ℂ ≃ₜ ℂ} (he : Within U e) :
    Within U e.symm := by
  obtain ⟨K,hK,hKU,hfix⟩ := he
  refine ⟨K,hK,hKU,fun x hx => ?_⟩
  exact e.symm_apply_eq.mpr (hfix hx).symm

private theorem Within.trans {U : Set ℂ} {e f : ℂ ≃ₜ ℂ}
    (he : Within U e) (hf : Within U f) : Within U (e.trans f) := by
  obtain ⟨K,hK,hKU,he⟩ := he
  obtain ⟨L,hL,hLU,hf⟩ := hf
  refine ⟨K ∪ L,hK.union hL,union_subset hKU hLU,fun z hz => ?_⟩
  change f (e z) = z
  rw [show e z = z from he (fun h => hz (Or.inl h))]
  exact hf (fun h => hz (Or.inr h))

private theorem Within.mono {U V : Set ℂ} {e : ℂ ≃ₜ ℂ}
    (he : Within U e) (hUV : U ⊆ V) : Within V e := by
  obtain ⟨K,hK,hKU,hfix⟩ := he
  exact ⟨K,hK,hKU.trans hUV,hfix⟩

private theorem Within.eq_outside {U : Set ℂ} {e : ℂ ≃ₜ ℂ}
    (he : Within U e) {x : ℂ} (hx : x ∉ U) : e x = x := by
  obtain ⟨K,_,hKU,hfix⟩ := he
  exact hfix (fun h => hx (hKU h))

private theorem Within.mapsTo {U : Set ℂ} {e : ℂ ≃ₜ ℂ} (he : Within U e) : MapsTo e U U := by
  intro x hx
  by_contra hy
  have heq : e x = x := e.injective (he.eq_outside hy)
  exact hy (heq.symm ▸ hx)

private theorem neighbourhood_supported_move (U : Set ℂ) (hU : IsOpen U) (x : ℂ) (hx : x ∈ U) :
    ∃ r > 0, ∀ y ∈ ball x r, ∃ e : ℂ ≃ₜ ℂ, Within U e ∧ e x = y := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hU x hx
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨r,hr,fun y hy => ?_⟩
  obtain ⟨e,he,hfix⟩ := exists_ball_supported_move x y r hr hy
  refine ⟨e,⟨closedBall x r, isCompact_closedBall x r, ?_, ?_⟩,he⟩
  · apply subset_trans (closedBall_subset_ball (by dsimp [r]; linarith)) hball
  · exact hfix.mono (compl_subset_compl.mpr ball_subset_closedBall)

private theorem exists_supported_move (U : Set ℂ) (hU : IsOpen U) (hC : IsPreconnected U)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ e : ℂ ≃ₜ ℂ, Within U e ∧ e x = y := by
  let A := {z : ℂ | ∃ e : ℂ ≃ₜ ℂ, Within U e ∧ e x = z}
  have hA : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro z ⟨e,he,rfl⟩
    obtain ⟨r,hr,H⟩ := neighbourhood_supported_move U hU (e x) (he.mapsTo hx)
    refine ⟨r,hr,fun w hw => ?_⟩
    obtain ⟨f,hf,hw⟩ := H w hw
    exact ⟨e.trans f,he.trans hf,hw⟩
  have hB : IsOpen (U \ A) := by
    rw [Metric.isOpen_iff]
    rintro z ⟨hz,hzA⟩
    obtain ⟨r,hr,H⟩ := neighbourhood_supported_move U hU z hz
    refine ⟨r,hr,fun w hw => ?_⟩
    obtain ⟨f,hf,hfw⟩ := H w hw
    refine ⟨hfw ▸ hf.mapsTo hz, ?_⟩
    rintro ⟨e,he,hew⟩
    exact hzA ⟨e.trans f.symm,he.trans hf.symm,
      by change f.symm (e x) = z; rw [hew,← hfw,Homeomorph.symm_apply_apply]⟩
  have hsub : U ⊆ A ∪ (U \ A) := by
    intro z hz
    by_cases h : z ∈ A
    · exact Or.inl h
    · exact Or.inr ⟨hz,h⟩
  have hDisj : Disjoint A (U \ A) := disjoint_left.mpr fun _ h h' => h'.2 h
  rcases hC.subset_or_subset hA hB hDisj hsub with h | h
  · exact h hy
  · exact False.elim ((h hx).2 ⟨Homeomorph.refl ℂ,within_refl U,rfl⟩)

private theorem isPreconnected_unit_disk_diff_finite {S : Set ℂ} (hS : S.Finite) :
    IsPreconnected (ball (0 : ℂ) 1 \ S) := by
  let e := Homeomorph.unitBall (E := ℂ)
  let f (z : ℂ) : ℂ := (e z : ℂ)
  have hf : Injective f := fun _ _ h => e.injective (Subtype.ext h)
  have hS' : (f ⁻¹' S).Countable := hS.countable.preimage hf
  have hRank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.equivRealProdCLM.toLinearEquiv.rank_eq, rank_prod', Module.rank_self]
    norm_num
  have hC : IsPreconnected (f ⁻¹' S)ᶜ :=
    (hS'.isConnected_compl_of_one_lt_rank hRank).2
  have hImage : f '' (f ⁻¹' S)ᶜ = ball (0 : ℂ) 1 \ S := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨(e w).property,hw⟩
    · rintro ⟨hz,hzS⟩
      let w := e.symm ⟨z,hz⟩
      have hw : f w = z := congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)
      exact ⟨w,fun h => hzS (hw ▸ h),hw⟩
  rw [← hImage]
  exact hC.image f (continuous_subtype_val.comp e.continuous).continuousOn

/-- A complex open ball remains preconnected after removing its center. -/
theorem isPreconnected_ball_diff_singleton (b : ℂ) (r : ℝ) (hr : 0 < r) :
    IsPreconnected (ball b r \ {b}) := by
  let e : ℂ ≃ₜ ℂ := (Homeomorph.smulOfNeZero r hr.ne').trans
    (IsometryEquiv.vaddConst b).toHomeomorph
  have hBall : e '' ball (0 : ℂ) 1 = ball b r :=
    (OpenPartialHomeomorph.unitBallBall b r hr).image_source_eq_target
  have hFin : (e ⁻¹' {b}).Finite := (finite_singleton b).preimage e.injective.injOn
  have he : e '' (ball (0 : ℂ) 1 \ (e ⁻¹' {b})) = ball b r \ {b} := by
    rw [← hBall]
    ext y
    constructor
    · rintro ⟨z,⟨hz,hzb⟩,rfl⟩
      exact ⟨mem_image_of_mem e hz,hzb⟩
    · rintro ⟨⟨z,hz,rfl⟩,hzb⟩
      exact ⟨z,⟨hz,hzb⟩,rfl⟩
  rw [← he]
  exact (isPreconnected_unit_disk_diff_finite hFin).image e e.continuous.continuousOn

private theorem isPreconnected_open_diff_singleton
    (U : Set ℂ) (hU : IsOpen U) (hC : IsPreconnected U) (b : ℂ) :
    IsPreconnected (U \ {b}) := by
  by_cases hbU : b ∈ U
  · obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU b hbU
    let B := ball b r
    have hbB : b ∈ B := mem_ball_self hr
    have hB : IsPreconnected (B \ {b}) := isPreconnected_ball_diff_singleton b r hr
    have hBU : B \ {b} ⊆ U \ {b} := sdiff_subset_sdiff_left hrU
    intro L R hL hR hCover hLeft hRight
    by_contra hNone
    have hChoose : B \ {b} ⊆ L ∨ B \ {b} ⊆ R := by
      by_cases hLeft' : ((B \ {b}) ∩ L).Nonempty
      · left
        intro z hz
        rcases hCover (hBU hz) with h | h
        · exact h
        · obtain ⟨w,hw,hLR⟩ := hB L R hL hR (hBU.trans hCover) hLeft' ⟨z,hz,h⟩
          exact False.elim (hNone ⟨w,hBU hw,hLR⟩)
      · right
        intro z hz
        rcases hCover (hBU hz) with h | h
        · exact False.elim (hLeft' ⟨z,hz,h⟩)
        · exact h
    have hExtend {A D : Set ℂ} (hA : IsOpen A) (hD : IsOpen D)
        (hAD : U \ {b} ⊆ A ∪ D) (hAB : B \ {b} ⊆ A)
        (hAL : ((U \ {b}) ∩ A).Nonempty) (hDR : ((U \ {b}) ∩ D).Nonempty)
        (hN : ¬ ((U \ {b}) ∩ (A ∩ D)).Nonempty) : False := by
      have hNew : U ⊆ (A ∪ B) ∪ D := by
        intro p hp
        by_cases hpb : p = b
        · exact Or.inl (Or.inr (hpb ▸ hbB))
        · rcases hAD ⟨hp,hpb⟩ with ha | hd
          · exact Or.inl (Or.inl ha)
          · exact Or.inr hd
      have hNewA : (U ∩ (A ∪ B)).Nonempty := by
        obtain ⟨p,hp,hpa⟩ := hAL
        exact ⟨p,hp.1,Or.inl hpa⟩
      have hNewD : (U ∩ D).Nonempty := by
        obtain ⟨p,hp,hpd⟩ := hDR
        exact ⟨p,hp.1,hpd⟩
      have hNewOpen : IsOpen (U ∩ ((A ∪ B) ∩ D)) :=
        hU.inter ((hA.union isOpen_ball).inter hD)
      obtain ⟨p,⟨hp,hpa,hpd⟩,hpne⟩ := (dense_compl_singleton b).inter_open_nonempty _
        hNewOpen (hC _ _ (hA.union isOpen_ball) hD hNew hNewA hNewD)
      have hpa' : p ∈ A := hpa.elim id fun h => hAB ⟨h,hpne⟩
      exact hN ⟨p,⟨hp,hpne⟩,hpa',hpd⟩
    rcases hChoose with hBL | hBR
    · exact hExtend hL hR hCover hBL hLeft hRight hNone
    · rw [union_comm] at hCover
      rw [inter_comm L R] at hNone
      exact hExtend hR hL hCover hBR hRight hLeft hNone
  · have hEq : U \ {b} = U := by
      ext p
      exact ⟨fun h => h.1,fun hp => ⟨hp,fun h => hbU ((mem_singleton_iff.mp h) ▸ hp)⟩⟩
    rwa [hEq]

/-- Moving a point inside a connected open plane region can fix both its
complement and one protected point in that region. -/
theorem exists_supported_point_move_avoiding_singleton
    (U : Set ℂ) (hU : IsOpen U) (hC : IsPreconnected U) (b : ℂ)
    {x y : ℂ} (hx : x ∈ U \ {b}) (hy : y ∈ U \ {b}) :
    ∃ e : ℂ ≃ₜ ℂ, EqOn e id (U \ {b})ᶜ ∧ e x = y := by
  obtain ⟨e,he,hxy⟩ := exists_supported_move (U \ {b}) (hU.sdiff isClosed_singleton)
    (isPreconnected_open_diff_singleton U hU hC b) hx hy
  exact ⟨e,fun _ hp => he.eq_outside hp,hxy⟩

/-- The two finite families of marked points are matched on the actual
disk by an ambient homeomorphism compactly supported in its interior
away from the protected finite set. In particular it fixes the disk
boundary and a neighbourhood of each protected point. -/
theorem exists_unit_disk_homeomorph_matching_marks {ι : Type*} [Fintype ι]
    (S : Set ℂ) (hS : S.Finite) (a b : ι → ℂ) (ha : Injective a) (hb : Injective b)
    (haU : ∀ i, a i ∈ ball (0 : ℂ) 1 \ S) (hbU : ∀ i, b i ∈ ball (0 : ℂ) 1 \ S) :
    ∃ (e : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ ball (0 : ℂ) 1 \ S ∧
      EqOn e id Kᶜ ∧ ∀ i, e (a i) = b i := by
  classical
  let U := ball (0 : ℂ) 1 \ S
  have hPartial (I : Finset ι) : ∃ e : ℂ ≃ₜ ℂ, Within U e ∧ ∀ i ∈ I, e (a i) = b i := by
    induction I using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl ℂ,within_refl U,by simp⟩
    | @insert i I hi ih =>
      obtain ⟨e,he,hDone⟩ := ih
      let P := S ∪ b '' (I : Set ι)
      let V := ball (0 : ℂ) 1 \ P
      have hP : P.Finite := hS.union (I.finite_toSet.image b)
      have hV : IsOpen V := isOpen_ball.sdiff hP.isClosed
      have hVU : V ⊆ U := fun _ hz => ⟨hz.1,fun hs => hz.2 (Or.inl hs)⟩
      have hx0 := he.mapsTo (haU i)
      have hx : e (a i) ∈ V := by
        refine ⟨hx0.1, ?_⟩
        intro hit
        rcases (show e (a i) ∈ S ∪ b '' (I : Set ι) from hit) with hS' | ⟨j,hj,hEq⟩
        · exact hx0.2 hS'
        · have heq : a j = a i := e.injective ((hDone j hj).trans hEq)
          exact hi ((ha heq) ▸ hj)
      have hy : b i ∈ V := by
        refine ⟨(hbU i).1, ?_⟩
        intro hit
        rcases (show b i ∈ S ∪ b '' (I : Set ι) from hit) with hS' | ⟨j,hj,hEq⟩
        · exact (hbU i).2 hS'
        · exact hi ((hb hEq) ▸ hj)
      obtain ⟨f,hf,hfi⟩ := exists_supported_move V hV (isPreconnected_unit_disk_diff_finite hP) hx hy
      refine ⟨e.trans f,he.trans (hf.mono hVU),fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hfi
      · change f (e (a j)) = b j
        rw [hDone j hj]
        exact hf.eq_outside (fun hz => hz.2 (Or.inr ⟨j,hj,rfl⟩))
  obtain ⟨e,⟨K,hK,hKU,hfix⟩,hAll⟩ := hPartial Finset.univ
  exact ⟨e,K,hK,hKU,hfix,fun i => hAll i (Finset.mem_univ i)⟩

private theorem continuous_inv_conjugate (e : ℂ ≃ₜ ℂ) {K : Set ℂ}
    (hK : K ⊆ ball (0 : ℂ) 1 \ ({0} : Set ℂ)) (hfix : EqOn e id Kᶜ) :
    Continuous (fun z : ℂ => (e z⁻¹)⁻¹) := by
  have h0 : e 0 = 0 := hfix (fun h => (hK h).2 (mem_singleton 0))
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    have hn : ∀ᶠ w : ℂ in 𝓝 (0 : ℂ), w ∈ ball (0 : ℂ) 1 := Metric.ball_mem_nhds _ zero_lt_one
    have he : (fun w : ℂ => (e w⁻¹)⁻¹) =ᶠ[𝓝 (0 : ℂ)] id := hn.mono fun w hw => by
      by_cases hw0 : w = 0
      · simp [hw0,h0]
      have hwNorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hwSmall : ‖w‖ < 1 := by simpa only [mem_ball,dist_zero_right] using hw
      have hwInv : 1 ≤ ‖w⁻¹‖ := by
        rw [norm_inv, ←one_div]
        exact (le_div_iff₀ hwNorm).mpr (by simpa only [one_mul] using hwSmall.le)
      have hOut : w⁻¹ ∉ K := fun h => hwInv.not_gt (by
        simpa only [mem_ball,dist_zero_right] using (hK h).1)
      change (e w⁻¹)⁻¹ = w
      rw [show e w⁻¹ = w⁻¹ from hfix hOut, inv_inv]
    exact continuousAt_id.congr_of_eventuallyEq he
  · have hIn : z⁻¹ ≠ (0 : ℂ) := inv_ne_zero hz
    have hMid : e z⁻¹ ≠ 0 := fun h => hIn (e.injective (h.trans h0.symm))
    have hComp : ContinuousAt (fun w : ℂ => e w⁻¹) z :=
      (e.continuous.continuousAt : ContinuousAt e z⁻¹).comp (continuousAt_inv₀ hz)
    exact hComp.inv₀ hMid

/-- The exterior version of the labelled point motion. All movements
are supported in a compact subset of the exterior. The homeomorphism
therefore fixes the unit circle and is the identity near infinity. -/
theorem exists_exterior_homeomorph_matching_marks {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (ha : Injective a) (hb : Injective b)
    (haU : ∀ i, 1 < ‖a i‖) (hbU : ∀ i, 1 < ‖b i‖) :
    ∃ (e : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ {z | 1 < ‖z‖} ∧
      EqOn e id Kᶜ ∧ ∀ i, e (a i) = b i := by
  have hInside (w : ℂ) (hw : 1 < ‖w‖) :
      w⁻¹ ∈ ball (0 : ℂ) 1 \ ({0} : Set ℂ) := by
    have hwNorm : 0 < ‖w‖ := zero_lt_one.trans hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp hwNorm
    refine ⟨?_,by simpa only [mem_singleton_iff] using inv_ne_zero hw0⟩
    rw [mem_ball,dist_zero_right,norm_inv,←one_div]
    exact (div_lt_one hwNorm).mpr hw
  obtain ⟨e,K,hC,hK,hfix,hMatch⟩ := exists_unit_disk_homeomorph_matching_marks
    ({0} : Set ℂ) (finite_singleton 0) (fun i => (a i)⁻¹) (fun i => (b i)⁻¹)
    (inv_injective.comp ha) (inv_injective.comp hb)
    (fun i => hInside _ (haU i)) (fun i => hInside _ (hbU i))
  have hFixSymm : EqOn e.symm id Kᶜ := fun x hx => e.symm_apply_eq.mpr (hfix hx).symm
  let F : ℂ ≃ₜ ℂ := {
    toFun := fun x => (e x⁻¹)⁻¹
    invFun := fun x => (e.symm x⁻¹)⁻¹
    left_inv := fun x => by simp
    right_inv := fun x => by simp
    continuous_toFun := continuous_inv_conjugate e hK hfix
    continuous_invFun := continuous_inv_conjugate e.symm hK hFixSymm
  }
  refine ⟨F, (fun z : ℂ => z⁻¹) '' K, ?_, ?_, ?_, ?_⟩
  · apply hC.image_of_continuousOn
    intro w hw
    exact (continuousAt_inv₀ ((hK hw).2 ∘ (mem_singleton_iff.mpr ·))).continuousWithinAt
  · rintro _ ⟨w,hw,rfl⟩
    have hw0 : w ≠ 0 := by simpa only [mem_singleton_iff] using (hK hw).2
    have hwNorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have hw1 : ‖w‖ < 1 := by simpa only [mem_ball,dist_zero_right] using (hK hw).1
    change 1 < ‖w⁻¹‖
    rw [norm_inv,←one_div, lt_div_iff₀ hwNorm,one_mul]
    exact hw1
  · intro x hx
    have hOut : x⁻¹ ∉ K := fun h => hx ⟨x⁻¹,h,inv_inv x⟩
    change (e x⁻¹)⁻¹ = x
    rw [show e x⁻¹ = x⁻¹ from hfix hOut, inv_inv]
  · intro i
    change (e (a i)⁻¹)⁻¹ = b i
    rw [hMatch,inv_inv]

/-- Match all finite labels on their prescribed sides of one circle.
The ambient map agrees with the identity near the circle and near
infinity, so it preserves the entire prescribed parametrization. -/
theorem exists_circle_fixed_homeomorph_matching_marks {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (ha : Injective a) (hb : Injective b) (haBoundary : ∀ i, ‖a i‖ ≠ 1)
    (hbBoundary : ∀ i, ‖b i‖ ≠ 1) (hSides : ∀ i, ‖a i‖ < 1 ↔ ‖b i‖ < 1) :
    ∃ (e : ℂ ≃ₜ ℂ) (K : Set ℂ), IsCompact K ∧ K ⊆ (sphere (0 : ℂ) 1)ᶜ ∧
      EqOn e id Kᶜ ∧ ∀ i, e (a i) = b i := by
  classical
  let I := {i : ι // ‖a i‖ < 1}
  let O := {i : ι // 1 < ‖a i‖}
  have hOut (i : ι) (h : 1 < ‖a i‖) : 1 < ‖b i‖ := by
    have hnb : ¬‖b i‖ < 1 := fun hbi => h.not_gt ((hSides i).mpr hbi)
    exact (le_of_not_gt hnb).lt_of_ne (hbBoundary i).symm
  obtain ⟨e,K,hK,hKin,hfix,he⟩ := exists_unit_disk_homeomorph_matching_marks ∅
    finite_empty (a ∘ (Subtype.val : I → ι)) (b ∘ (Subtype.val : I → ι))
    (ha.comp Subtype.val_injective) (hb.comp Subtype.val_injective)
    (fun i => ⟨by simpa only [Function.comp_apply,mem_ball,dist_zero_right] using i.property,
      notMem_empty _⟩)
    (fun i => ⟨by simpa only [Function.comp_apply,mem_ball,dist_zero_right] using (hSides i).mp i.property,
      notMem_empty _⟩)
  obtain ⟨f,L,hL,hLout,hffix,hf⟩ := exists_exterior_homeomorph_matching_marks
    (a ∘ (Subtype.val : O → ι)) (b ∘ (Subtype.val : O → ι))
    (ha.comp Subtype.val_injective) (hb.comp Subtype.val_injective)
    (fun i => i.property) (fun i => hOut i i.property)
  refine ⟨e.trans f,K ∪ L,hK.union hL,?_,?_,?_⟩
  · intro x hx hCircle
    have hn : ‖x‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hCircle
    rcases hx with hx | hx
    · have hx' : ‖x‖ < 1 := by simpa only [mem_ball,dist_zero_right] using (hKin hx).1
      exact hx'.ne hn
    · exact (hLout hx).ne hn.symm
  · intro x hx
    change f (e x) = x
    rw [show e x = x from hfix (fun h => hx (Or.inl h))]
    exact hffix (fun h => hx (Or.inr h))
  · intro i
    change f (e (a i)) = b i
    by_cases hi : ‖a i‖ < 1
    · rw [show e (a i) = b i from he ⟨i,hi⟩]
      exact hffix (fun hit => ((hSides i).mp hi).not_gt (hLout hit))
    · have ho : 1 < ‖a i‖ := (le_of_not_gt hi).lt_of_ne (haBoundary i).symm
      have hNot : a i ∉ K := fun hit => hi (by
        simpa only [mem_ball,dist_zero_right] using (hKin hit).1)
      rw [show e (a i) = a i from hfix hNot]
      exact hf ⟨i,ho⟩

end WP.Topology.PlanarMarkedPointMotion
