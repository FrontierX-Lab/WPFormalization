import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.NativeInjectiveArea
import Papers.WP.Proof.Spectral.Funnel.PingPong.EffectiveParabolicRepresentation
import Papers.WP.Proof.Geometry.PoincareNearBoundary

/-! The original two-parabolic group above the cusp opening has an
injective near-boundary region of infinite physical area. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Function MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Pointwise Topology

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Spectral.FunnelPingPongProof WP.Geometry.HyperbolicDirichlet

private def WideSector (w k : ℝ) (p : Bool × Bool) (z : ℍ) : Prop :=
  w-k ≤ letterSign p.2 * signedCoordinate p.1 z

private theorem opposite_wideSector_coord (w k : ℝ) (hk : 1 < k) (hw : 2*k < w)
    (p : Bool × Bool) (z : ℍ) (hz : WideSector w k p z) :
    |signedCoordinate (!p.1) z| ≤ k := by
  have hNorm : w-k ≤ ‖(if p.1 then (z : ℂ) else (z : ℂ)⁻¹)‖ := by
    rcases p with ⟨a,b⟩
    cases a <;> cases b
    all_goals unfold WideSector letterSign signedCoordinate at hz
    all_goals simp only [Bool.false_eq_true,↓reduceIte,one_mul,neg_one_mul,neg_neg] at hz ⊢
    · exact hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
    · exact hz.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    · exact hz.trans ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    · exact hz.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hPos : 0 < w-k := by linarith
  have hInv : ‖(if p.1 then (z : ℂ) else (z : ℂ)⁻¹)‖⁻¹ ≤ k :=
    (inv_anti₀ hPos hNorm).trans ((inv_le_one_of_one_le₀ (by linarith)).trans hk.le)
  rcases p with ⟨a,b⟩
  cases a
  · simp only [Bool.false_eq_true,↓reduceIte,norm_inv,inv_inv] at hInv
    unfold signedCoordinate
    simp only [Bool.not_false,↓reduceIte]
    exact (Complex.abs_re_le_norm _).trans hInv
  · simp only [↓reduceIte,← norm_inv] at hInv
    unfold signedCoordinate
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,abs_neg]
    exact (Complex.abs_re_le_norm _).trans hInv

private theorem wideSector_after_letter (w k : ℝ) (p : Bool × Bool) (z : ℍ)
    (hz : |signedCoordinate p.1 z| ≤ k) : WideSector w k p (sourceLetter w p • z) := by
  unfold WideSector
  rw [signed_coordinate_letter]
  have he := abs_le.mp hz
  rcases p with ⟨a,b⟩
  cases b <;> unfold letterSign <;> simp only [Bool.false_eq_true,↓reduceIte,neg_one_mul,one_mul]
  all_goals linarith

private theorem reduced_word_wideSector (w k : ℝ) (hk : 1 < k) (hw : 2*k < w)
    (z : ℍ) (hz : ∀ a : Bool, |signedCoordinate a z| ≤ k)
    (p : Bool × Bool) (l : List (Bool × Bool)) (hr : FreeGroup.IsReduced (p::l)) :
    WideSector w k p (sourceWord w (p::l) • z) := by
  induction l generalizing p with
  | nil =>
    simpa only [sourceWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] using
      wideSector_after_letter w k p z (hz p.1)
  | cons t l ih =>
    have hR := FreeGroup.isReduced_cons_cons.mp hr
    have he := ih t hR.2
    rw [sourceWord_cons,mul_smul]
    by_cases h : p.1 = t.1
    · have hpt : p = t := Prod.ext h (hR.1 h)
      rw [hpt]
      unfold WideSector at *
      rw [signed_coordinate_letter]
      linarith
    · apply wideSector_after_letter
      have hop : p.1 = !t.1 := by
        cases hp : p.1 <;> cases ht : t.1 <;> simp_all
      rw [hop]
      exact opposite_wideSector_coord w k hk hw t _ he

private theorem wideSector_not_central (w k : ℝ) (hw : 2*k < w)
    (p : Bool × Bool) (z : ℍ) (h : WideSector w k p z) :
    ¬ (∀ a : Bool, |signedCoordinate a z| ≤ k) := by
  intro hC
  have hArg := abs_le.mp (hC p.1)
  unfold WideSector at h
  rcases p with ⟨a,b⟩
  cases b <;> unfold letterSign at h <;> simp only [Bool.false_eq_true,↓reduceIte,neg_one_mul,one_mul] at h
  all_goals linarith

private theorem nearBoundaryRectangle_central (k : ℝ) (hk : 1 < k)
    {z : ℍ} (hz : z ∈ nearBoundaryRectangle k⁻¹ (k-k⁻¹) 1) :
    ∀ a : Bool, |signedCoordinate a z| ≤ k := by
  have hk₀ : 0 < k := zero_lt_one.trans hk
  have hInv : 0 < k⁻¹ := inv_pos.mpr hk₀
  have hLo : k⁻¹ ≤ z.re := hz.1.1
  have hHi := hz.1.2
  change z.re < k⁻¹ + (k-k⁻¹) at hHi
  have hzPos := hInv.trans_le hLo
  intro a
  cases a
  · have hS : (z.re)⁻¹ ≤ k := by
      have he := inv_anti₀ hInv hLo
      rwa [inv_inv] at he
    have he := inv_anti₀ hzPos (Complex.re_le_norm (z : ℂ))
    have hE := (Complex.abs_re_le_norm ((z : ℂ)⁻¹)).trans (by simpa only [norm_inv] using he)
    simpa only [signedCoordinate,Bool.false_eq_true,↓reduceIte,abs_neg] using hE.trans hS
  · simpa only [signedCoordinate,↓reduceIte,abs_of_pos hzPos] using
      (show z.re ≤ k by linarith)

private theorem source_no_overlap_center (w k : ℝ) (hk : 1 < k) (hw : 2*k < w)
    (x : FreeGroup Bool) (z : ℍ) (hz : ∀ a : Bool, |signedCoordinate a z| ≤ k)
    (h : ∀ a : Bool, |signedCoordinate a (sourcePSLHom w x • z)| ≤ k) : x = 1 := by
  by_contra hn
  have hNe : x.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hn
  have hr := FreeGroup.isReduced_toWord (x := x)
  rw [sourcePSLHom_smul,sourceHom_toWord] at h
  rcases ho : x.toWord with _ | ⟨p,l⟩
  · exact hNe ho
  · rw [ho] at h hr
    exact (wideSector_not_central w k hw p _ (reduced_word_wideSector w k hk hw z hz p l hr)) h

/-- No actual cofinite projective group is conjugate to the literal
two-parabolic group at a parameter strictly above two. -/
theorem noncofinite_of_open_parabolic_pair (Γ : SurfaceGroup) (w : ℝ) (hw : 2 < w) (C : PSL2)
    (hΓ : (Deck Γ).map (MulAut.conj C).toMonoidHom = (sourcePSLHom w).range) :
    area Γ univ = ⊤ := by
  let k := (1+w/2)/2
  have hk : 1 < k := by dsimp [k]; linarith
  have hk₂ : 2*k < w := by dsimp [k]; linarith
  let T := nearBoundaryRectangle k⁻¹ (k-k⁻¹) 1
  let S := (fun z : ℍ => C • z) ⁻¹' T
  have hT : MeasurableSet T :=
    (measurableSet_Ico.preimage UpperHalfPlane.continuous_re.measurable).inter
      (isOpen_lt UpperHalfPlane.continuous_im continuous_const).measurableSet
  have hS : MeasurableSet S := hT.preimage (Homeomorph.smul C).continuous.measurable
  have hK : 0 < k-k⁻¹ :=
    sub_pos.mpr ((inv_lt_one_of_one_lt₀ hk).trans hk)
  have hV : volume S = ⊤ := by
    have he := (WP.V5.RootedHolonomy.measurePreserving_psl C).measure_preimage hT.nullMeasurableSet
    exact he.trans (volume_nearBoundaryRectangle _ _ _ hK zero_lt_one)
  have hInj : InjOn (projection Γ) S := by
    intro z hz z' hz' he
    obtain ⟨a,ha⟩ := (projection_eq_iff Γ z z').mp he
    have hMapped : C * (a : PSL2) * C⁻¹ ∈ (sourcePSLHom w).range := by
      rw [← hΓ]
      exact ⟨a,a.property,rfl⟩
    obtain ⟨u,hu⟩ := hMapped
    have hAct : sourcePSLHom w u • (C • z) = C • z' := by
      rw [hu,mul_smul,mul_smul,inv_smul_smul]
      exact congrArg (fun x : ℍ => C • x) ha
    have hOne := source_no_overlap_center w k hk hk₂ u (C • z)
      (nearBoundaryRectangle_central k hk hz)
      (fun b => hAct ▸ nearBoundaryRectangle_central k hk hz' b)
    rw [hOne,map_one,one_smul] at hAct
    exact (Homeomorph.smul C).injective hAct
  apply top_unique
  rw [← hV]
  exact volume_le_native_area_univ_of_injOn Γ hS hInj

#print axioms noncofinite_of_open_parabolic_pair

end WP.V5.Local.BorderedWP.TraceCoordinates
