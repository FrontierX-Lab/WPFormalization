import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDecodedPeripheralMarking
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPLabelledCodeUniqueness
import Papers.WP.Proof.Local.IntrinsicLift.CoreGroups

/-! Every original WP-generic punctured sphere has a strictly admissible
BC code with exactly the original root, origin, and labelled peripherals. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common
open WP.V5.Stage1.NativeQuotient
open WP.V5.Brownian.BC.FiniteForestGeometry WP.V5.Spectral.MixedPeripheralProof

namespace WP.V5.Brownian.BC

private abbrev IntermediateLabel (N : ℕ) :=
  {j : Fin (N+2) // j ≠ 0 ∧ j ≠ Fin.last (N+1)}

private def intermediateLabelEquiv (N : ℕ) : Fin N ≃ IntermediateLabel N where
  toFun i :=
    ⟨⟨i.val+1,by have := i.isLt; omega⟩,
      (fun h => by
        have he := congrArg Fin.val h
        change i.val+1 = 0 at he
        omega),
      (fun h => by
        have he := congrArg Fin.val h
        have hi := i.isLt
        change i.val+1 = N+1 at he
        omega)⟩
  invFun j := ⟨j.val.val-1,by
    have hm := j.val.isLt
    have h₀ : j.val.val ≠ 0 := fun h => j.property.1 (Fin.ext h)
    have h₁ : j.val.val ≠ N+1 := fun h => j.property.2 (Fin.ext h)
    omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv j := Subtype.ext (Fin.ext (by
    have h₀ : j.val.val ≠ 0 := fun h => j.property.1 (Fin.ext h)
    change j.val.val-1+1 = j.val.val
    omega))

private theorem labelMap_of_endpoint_permutation (N : ℕ) (e : Equiv.Perm (Fin (N + 2)))
    (h₀ : e 0 = 0) (h₁ : e (Fin.last (N + 1)) = Fin.last (N + 1)) :
    ∃ p : Equiv.Perm (Fin N), ∀ j, labelMap N p j = e j := by
  let b := intermediateLabelEquiv N
  have hMid (j : Fin (N+2)) : (j ≠ 0 ∧ j ≠ Fin.last (N+1)) ↔
      (e j ≠ 0 ∧ e j ≠ Fin.last (N+1)) := by
    constructor
    · rintro ⟨he₀,he₁⟩
      exact ⟨fun hx => he₀ (e.injective (hx.trans h₀.symm)),
        fun hx => he₁ (e.injective (hx.trans h₁.symm))⟩
    · rintro ⟨he₀,he₁⟩
      exact ⟨fun hx => he₀ ((congrArg e hx).trans h₀),
        fun hx => he₁ ((congrArg e hx).trans h₁)⟩
  let f : IntermediateLabel N ≃ IntermediateLabel N := Equiv.subtypeEquiv e hMid
  let p := (b.trans f).trans b.symm
  refine ⟨p,fun j => ?_⟩
  by_cases hj₀ : j = 0
  · subst j
    simp [labelMap,h₀]
  · by_cases hj₁ : j = Fin.last (N+1)
    · subst j
      apply Fin.ext
      simp [labelMap,h₁]
    · have hVal₀ : j.val ≠ 0 := fun h => hj₀ (Fin.ext h)
      have hVal₁ : j.val ≠ N+1 := fun h => hj₁ (Fin.ext h)
      let z : IntermediateLabel N := ⟨j,hj₀,hj₁⟩
      rw [labelMap,dite_eq_right hVal₀,dite_eq_right hVal₁]
      change (b (p (b.symm z))).val = e j
      simp only [p,Equiv.trans_apply,Equiv.apply_symm_apply]
      rfl

universe u v w
variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u, v} Ψ}
  {H : WP.External.HyperbolicCurveGeometry.{u, v, w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}

set_option maxHeartbeats 2400000 in
-- The actual source subgroup, shape size, and fixed cusp labels are all dependent.
/-- The strict finite code of the actual generic WP point has the
precise frozen labelled geometry, preserving positive generator orientation
and the two original distinguished cusp labels. -/
theorem actual_wp_has_original_labelled_finite_BC_code_of_realization
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (hN : 1 ≤ N)
    (F : ClassicalFiniteGeometrySource)
    (X : G.Moduli 0 (N + 2) (fun _ => 0))
    (h : ActualOriginGenericLabelledGeometry (W.sourceCusps X)) :
    ∃ (t : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (p : Equiv.Perm (Fin N)),
      ActualFiniteWPLabelledCodeGeometry W F X t p := by
  classical
  let Δ := B.group 0 (N+2) hs X
  let S := W.sourceCusps X
  let i : Fin (N+2) := Fin.last (N+1)
  let _ := S.discrete
  let _ := S.free
  have hn : 3 ≤ N+2 := by omega
  have hArea := (liftForward_measurePreserving Δ S.lift).measure_preimage
    MeasurableSet.univ.nullMeasurableSet
  rw [preimage_univ,B.actualArea] at hArea
  have hf : OrbitSurface.area S.lift.group univ ≠ ⊤ :=
    hArea.trans_ne ENNReal.ofReal_ne_top
  have hA : (OrbitSurface.area S.lift.group univ).toReal = 2 * Real.pi * (((N+2 : ℕ) : ℝ)-2) := by
    rw [hArea,ENNReal.toReal_ofReal]
    · push_cast
      ring
    · have hN₂ : (2 : ℝ) ≤ (N+2 : ℕ) := by
        exact_mod_cast (show 2 ≤ N+2 by omega)
      push_cast at hN₂ ⊢
      exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) (by linarith only [hN₂])
  let Cusp := ActualOriginNullFanCell S i
  have hL (j : {j : Fin (N+2) // j ≠ i}) : ∃ q : Cusp, q.1 = j :=
    (actual_origin_null_fan_label_bijective S i h).2 j
  let r (j : {j : Fin (N+2) // j ≠ i}) := (hL j).choose
  have hr (j : {j : Fin (N+2) // j ≠ i}) : (r j).1 = j := (hL j).choose_spec
  have h0 : (0 : Fin (N+2)) ≠ i := by
    intro e
    have hh := congrArg Fin.val e
    change (0 : ℕ) = N+1 at hh
    omega
  let root := r ⟨0,h0⟩
  let t := actualOriginDecodedStrictFiniteTree S i hn hf hA h root
  have hSize : t.val.1.numLeaves = N := by
    have he := actual_origin_decoded_strict_finite_tree_num_leaves S i hn hf hA h root
    change t.val.1.numLeaves = (N+2)-2 at he
    simpa using he
  let R := F.realize t
  let Λ := actualGroup R.geometry.atlas R.geometry.holonomy
  let C := actualOriginDevelopingRootChange S i root
  have hG : Δ.val.group.map (MulAut.conj C).toMonoidHom = Λ.val.group :=
    (actual_origin_decoded_finite_realization_group S i hn hf hA h root R).symm
  let z : Fin (t.val.1.numLeaves+2) := Fin.last (t.val.1.numLeaves+1)
  let f (j : Fin (N+2)) : Fin (t.val.1.numLeaves+2) :=
    if hj : j = i then z else (actualOriginDecodedRetainedLabel S i hn hf hA h root
      R (r ⟨j,hj⟩)).castSucc
  have hF₀ : f 0 = 0 := by
    dsimp only [f]
    rw [dite_eq_right h0]
    change (actualOriginDecodedRetainedLabel S i hn hf hA h root R root).castSucc = 0
    rw [actual_origin_decoded_retained_root_label]
    rfl
  have hF₁ : f i = z := by simp [f]
  have hMark (j : Fin (N+2)) : ∃ d : Deck Λ,
      C * (S.peripheral.generator j : PSL2) * C⁻¹ =
        (d : PSL2) * (R.cusps.peripheral.generator (f j) : PSL2) * (d : PSL2)⁻¹ := by
    by_cases hj : j = i
    · subst j
      rw [hF₁]
      exact actual_origin_decoded_finite_realization_origin_peripheral S i hn hf hA h root R
    · let u := r ⟨j,hj⟩
      have he : (u.1 : Fin (N+2)) = j := congrArg Subtype.val (hr ⟨j,hj⟩)
      change ∃ d : Deck Λ, C * (S.peripheral.generator j : PSL2) * C⁻¹ =
        (d : PSL2) * (R.cusps.peripheral.generator (f j) : PSL2) * (d : PSL2)⁻¹
      rw [show f j = (actualOriginDecodedRetainedLabel S i hn hf hA h root R u).castSucc
        by exact dite_eq_right hj]
      have hh := actual_origin_decoded_retained_peripheral S i hn hf hA h root R u
      change ∃ d : Deck Λ, C * (S.peripheral.generator u.1 : PSL2) * C⁻¹ =
        (d : PSL2) * (R.cusps.peripheral.generator
          (actualOriginDecodedRetainedLabel S i hn hf hA h root R u).castSucc : PSL2) *
          (d : PSL2)⁻¹ at hh
      rwa [he] at hh
  have hInj : Function.Injective f := by
    intro j k hEq
    by_contra! hNe
    let P := conjugatePeripheralSystem S.peripheral C hG
    have hC (i' : Fin (N+2)) : (P.generator i' : PSL2) =
        C * (S.peripheral.generator i' : PSL2) * C⁻¹ := rfl
    obtain ⟨d,hd⟩ := hMark j
    obtain ⟨c,hc⟩ := hMark k
    rw [hEq,←hC] at hd
    rw [←hC] at hc
    refine P.distinct j k hNe ⟨c*d⁻¹,Or.inl (Subtype.ext ?_)⟩
    change (P.generator k : PSL2) = _ * (P.generator j : PSL2) * _
    rw [hd,hc]
    simp only [Subgroup.coe_mul,Subgroup.coe_inv]
    group
  let e := finCongr (congrArg (fun n => n+2) hSize)
  let g := e ∘ f
  have hGin : Function.Injective g := e.injective.comp hInj
  let σ : Equiv.Perm (Fin (N+2)) :=
    Equiv.ofBijective g (Finite.injective_iff_bijective.mp hGin)
  have hσ₀ : σ 0 = 0 := by change e (f 0) = 0; rw [hF₀]; apply Fin.ext; rfl
  have hσ₁ : σ i = i := by
    change e (f i) = i
    rw [hF₁]
    exact Fin.ext (by change t.val.1.numLeaves+1 = N+1; rw [hSize])
  obtain ⟨p,hp⟩ := labelMap_of_endpoint_permutation N σ hσ₀ hσ₁
  refine ⟨⟨t,hSize⟩,p,C,hG,fun j => ?_⟩
  have he : Fin.cast (congrArg (fun n => n+2) hSize.symm) (labelMap N p j) = f j := by
    rw [hp]
    change e.symm (e (f j)) = f j
    exact Equiv.symm_apply_apply e _
  rw [he]
  exact hMark j

/-- The original complete finite source supplies the strict labelled code. -/
theorem actual_wp_has_original_labelled_finite_BC_code
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (hN : 1 ≤ N)
    (X : G.Moduli 0 (N + 2) (fun _ => 0))
    (h : ActualOriginGenericLabelledGeometry (W.sourceCusps X)) :
    ∃ (t : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (p : Equiv.Perm (Fin N)),
      ActualFiniteWPLabelledCodeGeometry W actualClassicalFiniteGeometrySource X t p :=
  actual_wp_has_original_labelled_finite_BC_code_of_realization W hN
    actualClassicalFiniteGeometrySource X h

/-- The exact frozen labelled geometric clause is available almost
everywhere for the original genus-zero WP measure. -/
theorem actual_wp_ae_has_original_labelled_finite_BC_code
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (hN : 1 ≤ N) :
    ∀ᵐ X ∂G.wpMeasure 0 (N+2) (fun _ => 0),
      ∃ (t : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (p : Equiv.Perm (Fin N)),
        ActualFiniteWPLabelledCodeGeometry W actualClassicalFiniteGeometrySource X t p := by
  filter_upwards [actual_wp_ae_origin_cubic_and_single_retained_orbit W (by omega)] with X hX
  exact actual_wp_has_original_labelled_finite_BC_code W hN X hX

/-- Reconstruction uses each literal realization of the strict finite geometry. -/
theorem actual_wp_ae_has_original_labelled_finite_BC_code_of_realization
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (hN : 1 ≤ N)
    (F : ClassicalFiniteGeometrySource) :
    ∀ᵐ X ∂G.wpMeasure 0 (N+2) (fun _ => 0),
      ∃ (t : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (p : Equiv.Perm (Fin N)),
        ActualFiniteWPLabelledCodeGeometry W F X t p := by
  filter_upwards [actual_wp_ae_origin_cubic_and_single_retained_orbit W (by omega)] with X hX
  exact actual_wp_has_original_labelled_finite_BC_code_of_realization W hN F X hX

end WP.V5.Brownian.BC
