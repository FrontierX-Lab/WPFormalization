import Papers.WP.Proof.Spectral.Funnel.WaistFillingComplement.Target
import Papers.WP.Proof.Topology.Clutching.ComplexPhase
import Papers.WP.Proof.Topology.Clutching.CircleFundamentalGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! The two original punctures yield based loops with independent winding
numbers. The fixed open disk and its original path-connectedness give
noncyclicity at every basepoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace WP.V5.Spectral.WaistComplement.Classical

open WP.CircleLift WP.Critical.PantsCluster
open Set
open scoped unitInterval

private def affineOnCircle (a : ℝ) (w : Circle) : ℂ :=
  (a : ℂ) + ((1 - a : ℝ) : ℂ) * (w : ℂ)

private theorem affineOnCircle_ne_zero (a : ℝ) (ha : |a| ≠ |1 - a|) (w : Circle) :
    affineOnCircle a w ≠ 0 := by
  intro hz
  have h : (a : ℂ) = -(((1 - a : ℝ) : ℂ) * (w : ℂ)) := by
    change (a : ℂ) + ((1 - a : ℝ) : ℂ) * (w : ℂ) = 0 at hz
    exact eq_neg_of_add_eq_zero_left hz
  apply ha
  simpa only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one]
    using congrArg norm h

private theorem affineOnCircle_at_one (a : ℝ) : affineOnCircle a 1 = 1 := by
  simp [affineOnCircle]

private def affineCircleFamily {A : Type*} [TopologicalSpace A] (a : C(A, ℝ)) :
    C(A × I, ℂ) where
  toFun p := affineOnCircle (a p.1) (turnLoop 1 p.2)
  continuous_toFun := by
    have ha := a.continuous.comp (continuous_fst : Continuous (Prod.fst : A × I → A))
    have hLoop := continuous_subtype_val.comp ((turnLoop 1).continuous.comp
      (continuous_snd : Continuous (Prod.snd : A × I → I)))
    exact (Complex.continuous_ofReal.comp ha).add
      ((Complex.continuous_ofReal.comp (continuous_const.sub ha)).mul hLoop)

private def affineCircleCurve (a : ℝ) : C(I, ℂ) :=
  ⟨fun t ↦ affineOnCircle a (turnLoop 1 t), by
    have hturn : Continuous (fun t : I ↦ ((turnLoop 1 t : Circle) : ℂ)) :=
      (continuous_subtype_val : Continuous (fun w : Circle ↦ (w : ℂ))).comp
        (turnLoop 1).continuous
    exact continuous_const.add (continuous_const.mul hturn)⟩

private theorem phase_eq_one {z : ℂ} (hz : z ≠ 0) (h : z = 1) : phase z hz = 1 := by
  subst z
  exact phase_of_circle (1 : Circle)

private def affineCircleLoop (a : ℝ) (ha : |a| ≠ |1 - a|) : Path (1 : Circle) 1 where
  toContinuousMap := phaseMap (affineCircleCurve a)
    (fun t ↦ affineOnCircle_ne_zero a ha (turnLoop 1 t))
  source' := by
    refine phase_eq_one (affineOnCircle_ne_zero a ha (turnLoop 1 0)) ?_
    rw [Path.source, affineOnCircle_at_one]
  target' := by
    refine phase_eq_one (affineOnCircle_ne_zero a ha (turnLoop 1 1)) ?_
    rw [Path.target, affineOnCircle_at_one]

private theorem affineCircleLoop_homotopic {a b : ℝ} (ha : |a| ≠ |1 - a|) (hb : |b| ≠ |1 - b|)
    (A : C(I, ℝ)) (hA₀ : A 0 = a) (hA₁ : A 1 = b)
    (hA : ∀ s : I, |A s| ≠ |1 - A s|) :
    (affineCircleLoop a ha).Homotopic (affineCircleLoop b hb) := by
  let F := phaseMap (affineCircleFamily A)
    (fun p => affineOnCircle_ne_zero (A p.1) (hA p.1) (turnLoop 1 p.2))
  refine ⟨{ toFun := F
            continuous_toFun := F.continuous
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    apply Circle.ext
    change affineOnCircle (A 0) (turnLoop 1 t) / (‖affineOnCircle (A 0) (turnLoop 1 t)‖ : ℂ) = _
    rw [hA₀]
    rfl
  · intro t
    apply Circle.ext
    change affineOnCircle (A 1) (turnLoop 1 t) / (‖affineOnCircle (A 1) (turnLoop 1 t)‖ : ℂ) = _
    rw [hA₁]
    rfl
  · intro s t ht
    rcases ht with rfl | rfl
    · change F (s, 0) = (affineCircleLoop a ha) 0
      rw [Path.source]
      refine phase_eq_one (affineOnCircle_ne_zero (A s) (hA s) (turnLoop 1 0)) ?_
      rw [Path.source, affineOnCircle_at_one]
    · change F (s, 1) = (affineCircleLoop a ha) 1
      rw [Path.target]
      refine phase_eq_one (affineOnCircle_ne_zero (A s) (hA s) (turnLoop 1 1)) ?_
      rw [Path.target, affineOnCircle_at_one]

private theorem winding_affineCircleLoop_quarter :
    winding (affineCircleLoop (1/4) (by norm_num)) = 1 := by
  let A : C(I, ℝ) := ⟨fun s => (1 - (s : ℝ)) / 4,
    (continuous_const.sub continuous_subtype_val).div_const 4⟩
  have hA (s : I) : |A s| ≠ |1 - A s| := by
    have hs := s.property
    change |(1 - (s : ℝ)) / 4| ≠ |1 - (1 - (s : ℝ)) / 4|
    rw [abs_of_nonneg (by linarith [hs.2]), abs_of_nonneg (by linarith [hs.1])]
    intro h
    linarith [hs.1]
  have h := winding_homotopic (affineCircleLoop_homotopic (a := 1/4) (b := 0)
    (by norm_num) (by norm_num) A (by norm_num [A]) (by norm_num [A]) hA)
  have hZero : affineCircleLoop 0 (by norm_num) = turnLoop 1 := by
    apply Path.ext
    funext t
    apply Circle.ext
    change (phase (affineOnCircle 0 (turnLoop 1 t))
      (affineOnCircle_ne_zero 0 (by norm_num) (turnLoop 1 t)) : ℂ) = (turnLoop 1 t : ℂ)
    rw [phase_coe]
    simp [affineOnCircle]
  rw [h, hZero, winding_turnLoop]

private theorem winding_affineCircleLoop_seven_quarters :
    winding (affineCircleLoop (7/4) (by norm_num)) = 0 := by
  let A : C(I, ℝ) := ⟨fun s => 1 + (1 - (s : ℝ)) * (3/4), by fun_prop⟩
  have hA (s : I) : |A s| ≠ |1 - A s| := by
    have hs := s.property.2
    change |1 + (1 - (s : ℝ)) * (3/4)| ≠ |1 - (1 + (1 - (s : ℝ)) * (3/4))|
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]
    linarith
  have h := winding_homotopic (affineCircleLoop_homotopic (a := 7/4) (b := 1)
    (by norm_num) (by norm_num) A (by norm_num [A]) (by norm_num [A]) hA)
  have hOne : affineCircleLoop 1 (by norm_num) = Path.refl (1 : Circle) := by
    apply Path.ext
    funext t
    refine phase_eq_one (affineOnCircle_ne_zero 1 (by norm_num) (turnLoop 1 t)) ?_
    simp [affineOnCircle]
  rw [h, hOne, winding_refl]

private def pantsBase : GenericPants.openPantsDisk :=
  ⟨0, by norm_num [GenericPants.openPantsDisk]⟩

private def signedCirclePoint (b : ℝ) (w : Circle) : ℂ :=
  (b : ℂ) * (3 / 8 : ℂ) * (1 - (w : ℂ))

private theorem signedCirclePoint_factor (a b : ℝ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (w : Circle) :
    1 - 2 * (a : ℂ) * signedCirclePoint b w =
      affineOnCircle (if a = b then 1/4 else 7/4) w := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    norm_num [signedCirclePoint, affineOnCircle] <;> ring

private theorem signedCirclePoint_mem (b : ℝ) (hb : b = 1 ∨ b = -1) (w : Circle) :
    signedCirclePoint b w ∈ GenericPants.openPantsDisk := by
  have hB : ‖(b : ℂ)‖ = 1 := by
    rcases hb with rfl | rfl <;> simp
  have hnorm : ‖(1 : ℂ) - (w : ℂ)‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖(w : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, Circle.norm_coe]; norm_num
  have hAbs (a : ℝ) (ha : a = 1 ∨ a = -1) :
      1 - 2 * (a : ℂ) * signedCirclePoint b w ≠ 0 := by
    rw [signedCirclePoint_factor a b ha hb w]
    apply affineOnCircle_ne_zero
    by_cases h : a = b <;> norm_num [h]
  refine ⟨?_, ?_, ?_⟩
  · have hscale : ‖(3 / 8 : ℂ)‖ = (3 / 8 : ℝ) := by
      rw [show (3 / 8 : ℂ) = ((3 / 8 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    rw [signedCirclePoint, norm_mul, norm_mul, hB, one_mul, hscale]
    linarith only [hnorm]
  · intro h
    exact hAbs 1 (Or.inl rfl) (by rw [h]; norm_num)
  · intro h
    exact hAbs (-1) (Or.inr rfl) (by rw [h]; norm_num)

private def pantsCircleLoop (b : ℝ) (hb : b = 1 ∨ b = -1) : Path pantsBase pantsBase where
  toFun t := ⟨signedCirclePoint b (turnLoop 1 t), signedCirclePoint_mem b hb (turnLoop 1 t)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hLoop : Continuous (fun t : I => (turnLoop 1 t : ℂ)) :=
      continuous_subtype_val.comp (turnLoop 1).continuous
    exact continuous_const.mul (continuous_const.sub hLoop)
  source' := by
    apply Subtype.ext
    change signedCirclePoint b (turnLoop 1 0) = 0
    rw [Path.source]
    simp [signedCirclePoint]
  target' := by
    apply Subtype.ext
    change signedCirclePoint b (turnLoop 1 1) = 0
    rw [Path.target]
    simp [signedCirclePoint]

private def pantsCoordinate (a : ℝ) : C(GenericPants.openPantsDisk, ℂ) where
  toFun z := 1 - 2 * (a : ℂ) * (z : ℂ)
  continuous_toFun := continuous_const.sub (continuous_const.mul continuous_subtype_val)

private theorem pantsCoordinate_ne_zero (a : ℝ) (ha : a = 1 ∨ a = -1)
    (z : GenericPants.openPantsDisk) : pantsCoordinate a z ≠ 0 := by
  intro hz
  change 1 - 2 * (a : ℂ) * (z : ℂ) = 0 at hz
  rcases ha with rfl | rfl
  · apply z.property.2.1
    push_cast at hz
    linear_combination (-1/2 : ℂ) * hz
  · apply z.property.2.2
    push_cast at hz
    linear_combination (1/2 : ℂ) * hz

private def pantsPhase (a : ℝ) (ha : a = 1 ∨ a = -1) : C(GenericPants.openPantsDisk, Circle) :=
  phaseMap (pantsCoordinate a) (pantsCoordinate_ne_zero a ha)

private theorem pantsPhase_base (a : ℝ) (ha : a = 1 ∨ a = -1) : pantsPhase a ha pantsBase = 1 := by
  have h : pantsCoordinate a pantsBase = 1 := by simp [pantsCoordinate, pantsBase]
  apply Circle.ext
  simp only [pantsPhase, phaseMap_apply, phase_coe, h, norm_one, Complex.ofReal_one, div_one,
    Circle.coe_one]

private def pantsWinding (a : ℝ) (ha : a = 1 ∨ a = -1) :
    FundamentalGroup GenericPants.openPantsDisk pantsBase →* Multiplicative ℤ :=
  circleFundamentalGroupEquiv.toMonoidHom.comp
    (FundamentalGroup.mapOfEq (pantsPhase a ha) (pantsPhase_base a ha))

private theorem pantsWinding_circleLoop (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    ((pantsWinding a ha) (Path.Homotopic.Quotient.mk (pantsCircleLoop b hb))).toAdd =
      if a = b then 1 else 0 := by
  let γ : Path (1 : Circle) 1 := ((pantsCircleLoop b hb).map (pantsPhase a ha).continuous).cast
    (pantsPhase_base a ha).symm (pantsPhase_base a ha).symm
  change (circleFundamentalGroupEquiv
    (FundamentalGroup.mapOfEq (pantsPhase a ha) (pantsPhase_base a ha)
      (Path.Homotopic.Quotient.mk (pantsCircleLoop b hb)))).toAdd = _
  rw [FundamentalGroup.mapOfEq_apply]
  change (circleFundamentalGroupEquiv (Path.Homotopic.Quotient.mk γ)).toAdd = _
  rw [circleFundamentalGroupEquiv_loop]
  change winding γ = _
  let c : ℝ := if a = b then 1/4 else 7/4
  have hc : |c| ≠ |1 - c| := by
    dsimp [c]
    by_cases h : a = b <;> norm_num [h]
  have hLoop : γ = affineCircleLoop c hc := by
    apply Path.ext
    funext t
    apply Circle.ext
    change pantsCoordinate a ((pantsCircleLoop b hb) t) /
        (‖pantsCoordinate a ((pantsCircleLoop b hb) t)‖ : ℂ) =
      affineOnCircle c (turnLoop 1 t) / (‖affineOnCircle c (turnLoop 1 t)‖ : ℂ)
    have he : pantsCoordinate a ((pantsCircleLoop b hb) t) = affineOnCircle c (turnLoop 1 t) :=
      signedCirclePoint_factor a b ha hb (turnLoop 1 t)
    rw [he]
  rw [hLoop]
  by_cases h : a = b
  · simpa [c, h] using winding_affineCircleLoop_quarter
  · simpa [c, h] using winding_affineCircleLoop_seven_quarters

private theorem noncyclic_at_pantsBase :
    ¬ IsCyclic (FundamentalGroup GenericPants.openPantsDisk pantsBase) := by
  intro h
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp h
  let plus : FundamentalGroup GenericPants.openPantsDisk pantsBase :=
    Path.Homotopic.Quotient.mk (pantsCircleLoop 1 (Or.inl rfl))
  let minus : FundamentalGroup GenericPants.openPantsDisk pantsBase :=
    Path.Homotopic.Quotient.mk (pantsCircleLoop (-1) (Or.inr rfl))
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
    (show plus ∈ Subgroup.zpowers g from hg.symm ▸ Subgroup.mem_top plus)
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp
    (show minus ∈ Subgroup.zpowers g from hg.symm ▸ Subgroup.mem_top minus)
  let Wplus := pantsWinding 1 (Or.inl rfl)
  let Wminus := pantsWinding (-1) (Or.inr rfl)
  have hm1 : m * (Wplus g).toAdd = (1 : ℤ) := by
    have hp : (Wplus plus).toAdd = (1 : ℤ) := by
      simpa using pantsWinding_circleLoop 1 1 (Or.inl rfl) (Or.inl rfl)
    rw [← hm, map_zpow, toAdd_zpow, zsmul_eq_mul] at hp
    exact hp
  have hm0 : m * (Wminus g).toAdd = (0 : ℤ) := by
    have hp : (Wminus plus).toAdd = (0 : ℤ) := by
      simpa [show (-1 : ℝ) ≠ 1 by norm_num] using
        pantsWinding_circleLoop (-1) 1 (Or.inr rfl) (Or.inl rfl)
    rw [← hm, map_zpow, toAdd_zpow, zsmul_eq_mul] at hp
    exact hp
  have hn1 : n * (Wminus g).toAdd = (1 : ℤ) := by
    have hp : (Wminus minus).toAdd = (1 : ℤ) := by
      simpa using pantsWinding_circleLoop (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    rw [← hn, map_zpow, toAdd_zpow, zsmul_eq_mul] at hp
    exact hp
  have hmNZ : m ≠ 0 := by intro hm; rw [hm, zero_mul] at hm1; exact zero_ne_one hm1
  have hzero := (mul_eq_zero.mp hm0).resolve_left hmNZ
  rw [hzero, mul_zero] at hn1
  exact zero_ne_one hn1

/-- The two actual deleted points yield independent based winding maps. -/
theorem fixed_open_pants_pi1_noncyclic : FixedOpenPantsPi1Target := by
  intro x h
  let : PathConnectedSpace GenericPants.openPantsDisk := openPantsDisk_pathConnectedSpace
  exact noncyclic_at_pantsBase
    ((FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x pantsBase).isCyclic.mp h)

end WP.V5.Spectral.WaistComplement.Classical
