import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalLoopIteration
import Mathlib.Topology.Homotopy.Lifting

/-! A genuine sheet shift on a velocity disk, defined by actual radial continuation. -/

noncomputable section
set_option autoImplicit false
open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold Topology unitInterval

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

/-- Lifts through the original nonsingular exponential that meet at one
parameter agree on the entire unit interval. -/
theorem original_lift_eq_of_agree_at
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w) {K R : ℝ}
    (hK : 0 < K) (hShort : Real.sqrt K * R < Real.pi)
    (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) {p : M}
    {β₁ β₂ : ℝ → ℂ} {γ : ℝ → M}
    (hβ₁ : ContinuousOn β₁ (Icc 0 1)) (hβ₂ : ContinuousOn β₂ (Icc 0 1))
    (hEq₁ : EqOn (exponential w p ∘ β₁) γ (Icc 0 1))
    (hEq₂ : EqOn (exponential w p ∘ β₂) γ (Icc 0 1))
    (hD₁ : MapsTo β₁ (Icc 0 1) (tangentBall w p R))
    (hD₂ : MapsTo β₂ (Icc 0 1) (tangentBall w p R))
    {s : ℝ} (hs : s ∈ Icc 0 1) (he : β₁ s = β₂ s) : EqOn β₁ β₂ (Icc 0 1) := by
  let J := Icc (0 : ℝ) 1
  let D : Set ℂ := tangentBall w p R
  let P (v : D) := exponential w p v
  let b₁ (t : J) : D := ⟨β₁ t, hD₁ t.2⟩
  let b₂ (t : J) : D := ⟨β₂ t, hD₂ t.2⟩
  let _ : PreconnectedSpace J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hP : IsLocalHomeomorph P :=
    original_exponential_on_tangentBall_isLocalHomeomorph w hw hComplete hK hShort hCurv p
  have hb₁ : Continuous b₁ :=
    (continuousOn_iff_continuous_domRestrict.mp hβ₁).subtype_mk (fun t ↦ hD₁ t.2)
  have hb₂ : Continuous b₂ :=
    (continuousOn_iff_continuous_domRestrict.mp hβ₂).subtype_mk (fun t ↦ hD₂ t.2)
  have hEq : P ∘ b₁ = P ∘ b₂ := funext fun t ↦ (hEq₁ t.2).trans (hEq₂ t.2).symm
  have hSame := (T2Space.isSeparatedMap P).eq_of_comp_eq hP.isLocallyInjective hb₁ hb₂ hEq
    (⟨s, hs⟩ : J) (Subtype.ext he)
  intro t ht
  exact congrArg Subtype.val (congrFun hSame (⟨t, ht⟩ : J))

/-- Start at a distinct velocity over the base point and lift the radial
paths. The resulting map is a fixed-point-free local homeomorphism over
the original exponential on the smaller physical velocity disk. -/
theorem exists_original_exponential_sheet_shift
    (hw : SmoothWeight M w) (hComplete : GeodesicallyComplete w) {K R S : ℝ}
    (hK : 0 < K) (hR : 0 < R) (hS : 0 < S) (hShort : Real.sqrt K * R < Real.pi)
    (hCurv : ∀ q, |gaussianCurvature w q| ≤ K) (p : M)
    {u : ℂ} (hu : u ≠ 0) (huE : exponential w p u = p)
    (hBudget : Real.sqrt (pointWeight w p) * ‖u‖ + S ≤ R) :
    ∃ T : ℂ → ℂ, T 0 = u ∧
      IsLocalHomeomorphOn T (tangentBall w p S) ∧
      MapsTo T (tangentBall w p S) (tangentBall w p R) ∧
      EqOn (exponential w p ∘ T) (exponential w p) (tangentBall w p S) ∧
      ∀ x ∈ tangentBall w p S, T x ≠ x := by
  classical
  let μ := Real.sqrt (pointWeight w p)
  let E := exponential w p
  let U : Set ℂ := tangentBall w p S
  let D : Set ℂ := tangentBall w p R
  let P (v : D) := E v
  have hUO : IsOpen U := (tangentBall w p S).isOpen
  have hUmem (x : ℂ) : x ∈ U ↔ μ * ‖x‖ < S := mem_tangentBall_iff_physical_norm w p S x
  have hDmem (x : ℂ) : x ∈ D ↔ μ * ‖x‖ < R := mem_tangentBall_iff_physical_norm w p R x
  have hU0 : (0 : ℂ) ∈ U := (hUmem _).mpr (by simpa using hS)
  have hμ : 0 < μ := Real.sqrt_pos.mpr (pointWeight_pos w p)
  have hμu : 0 ≤ μ * ‖u‖ := mul_nonneg hμ.le (norm_nonneg _)
  have hSle : S ≤ R := by linarith only [hBudget, hμu]
  have huD : u ∈ D := (hDmem _).mpr (by linarith only [hBudget, hS])
  have hUD : U ⊆ D := fun x hx ↦ (hDmem x).mpr (((hUmem x).mp hx).trans_le hSle)
  have hP : IsLocalHomeomorph P :=
    original_exponential_on_tangentBall_isLocalHomeomorph w hw hComplete hK hShort hCurv p
  have hLift (x : U) :
      ∃ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) ∧ β 0 = u ∧
        EqOn (E ∘ β) (fun t : ℝ ↦ E (t • (x : ℂ))) (Icc 0 1) ∧
        MapsTo β (Icc 0 1) D := by
    let γ (t : ℝ) := E (t • (x : ℂ))
    have hγ := initialGeodesic_original_exponential_line w hComplete p (x : ℂ)
    have hγC : IsC1Curve A γ := ⟨hγ.1.1, fun i ↦ (hγ.1.2 i).1.of_le (by simp)⟩
    have hStart : E u = γ 0 := huE.trans hγ.2.1.symm
    have hLen : (∫ s in (0 : ℝ)..1, curveSpeed w γ s) = μ * ‖(x : ℂ)‖ := by
      have he (t : ℝ) : curveSpeed w γ t = μ * ‖(x : ℂ)‖ :=
        initialGeodesic_curveSpeed_eq w hγ hw t
      simp only [he, intervalIntegral.integral_const, sub_zero, one_smul]
    have hB : μ * ‖u‖ + (∫ s in (0 : ℝ)..1, curveSpeed w γ s) < R := by
      rw [hLen]
      exact (add_lt_add_right ((hUmem x).mp x.2) _).trans_le hBudget
    obtain ⟨β, hC, h0, hEq, hD, _⟩ := exists_original_exponential_path_lift w hw
      hComplete hK hR hShort hCurv p hγC hStart hB
    exact ⟨β, hC, h0, hEq, hD⟩
  choose β hβ hβ0 hβEq hβD using hLift
  let B (t : I × U) : D := ⟨β t.2 t.1, hβD t.2 t.1.2⟩
  have hEc : Continuous E := continuous_original_exponential w hw p
  let H : C(I × U, M) :=
    ⟨fun tx ↦ E ((tx.1 : ℝ) • (tx.2 : ℂ)),
      hEc.comp ((continuous_subtype_val.comp continuous_fst).smul
        (continuous_subtype_val.comp continuous_snd))⟩
  have hB : Continuous B := hP.continuous_lift (T2Space.isSeparatedMap P) H
    (funext fun tx ↦ hβEq tx.2 tx.1.2) (by
      have he : (fun x : U ↦ B (0, x)) = fun _ ↦ (⟨u, huD⟩ : D) :=
        funext fun x ↦ Subtype.ext (hβ0 x)
      rw [he]
      exact continuous_const) (fun x ↦
      (continuousOn_iff_continuous_domRestrict.mp (hβ x)).subtype_mk (fun t ↦ hβD x t.2))
  let T (x : ℂ) : ℂ := if hx : x ∈ U then β ⟨x, hx⟩ 1 else x
  have hTD : MapsTo T U D := fun x hx ↦ by
    simpa only [T, dite_eq_left hx] using hβD ⟨x, hx⟩ (show (1 : ℝ) ∈ Icc 0 1 by simp)
  have hTE : EqOn (E ∘ T) E U := fun x hx ↦ by
    simpa only [T, Function.comp_apply, dite_eq_left hx, one_smul] using
      hβEq ⟨x, hx⟩ (show (1 : ℝ) ∈ Icc 0 1 by simp)
  have hTC : ContinuousOn T U := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hCont : Continuous (fun x : U ↦ (B ((1 : I), x) : ℂ)) :=
      continuous_subtype_val.comp (hB.comp (continuous_const.prodMk continuous_id))
    refine hCont.congr (fun x ↦ ?_)
    change ((B (1, x) : D) : ℂ) = T x
    simp [T, B, x.2]
  have hEOn : IsLocalHomeomorphOn E D :=
    (original_exponential_isLocalHomeomorphOn w hw hComplete hK hCurv p).mono fun x hx ↦
      (mul_lt_mul_of_pos_left ((hDmem x).mp hx) (Real.sqrt_pos.mpr hK)).trans hShort
  have hETOn : IsLocalHomeomorphOn (E ∘ T) U :=
    IsLocalHomeomorphOn.mk _ _ fun x hx ↦ by
      obtain ⟨e, hxe, he⟩ := hEOn x (hUD hx)
      refine ⟨e.restr U, ⟨hxe, by simpa only [hUO.interior_eq] using hx⟩, ?_⟩
      intro y hy
      exact (hTE (interior_subset hy.2)).trans (congrFun he y)
  have hTOn : IsLocalHomeomorphOn T U :=
    hETOn.of_comp_left (hEOn.mono hTD.image_subset)
      (fun x hx ↦ hTC.continuousAt (hUO.mem_nhds hx))
  have hRadD (x : U) : MapsTo (fun t : ℝ ↦ t • (x : ℂ)) (Icc 0 1) D := by
    intro t ht
    apply hDmem _ |>.mpr
    have htNorm : ‖t‖ ≤ 1 := by simpa [Real.norm_of_nonneg ht.1] using ht.2
    have hmul : ‖t • (x : ℂ)‖ ≤ ‖(x : ℂ)‖ := by
      rw [norm_smul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right htNorm (norm_nonneg (x : ℂ))
    exact (mul_le_mul_of_nonneg_left hmul hμ.le).trans_lt
      ((hDmem x).mp (hUD x.2))
  refine ⟨T, ?_, hTOn, hTD, hTE, ?_⟩
  · let z : U := ⟨0, hU0⟩
    have hC : ContinuousOn (fun _ : ℝ ↦ u) (Icc 0 1) := continuousOn_const
    have hEq : EqOn (E ∘ fun _ : ℝ ↦ u) (fun t : ℝ ↦ E (t • (z : ℂ))) (Icc 0 1) := by
      intro t _
      change E u = E (t • (0 : ℂ))
      rw [smul_zero]
      exact huE.trans (original_exponential_zero w hComplete p).symm
    have hβ0' := original_lift_eq_of_agree_at w hw hComplete hK hShort hCurv (hβ z) hC
      (hβEq z) hEq (hβD z) (fun _ _ ↦ huD)
      (show (0 : ℝ) ∈ Icc 0 1 by simp) (hβ0 z)
    simpa only [T, dite_eq_left hU0] using hβ0' (show (1 : ℝ) ∈ Icc 0 1 by simp)
  · intro x hx hFixed
    let y : U := ⟨x, hx⟩
    have he : β y 1 = (1 : ℝ) • (y : ℂ) := by
      rw [one_smul]
      change β y 1 = x
      change (if h : x ∈ U then β ⟨x, h⟩ 1 else x) = x at hFixed
      rw [dite_eq_left (show x ∈ U from hx)] at hFixed
      exact hFixed
    have hSame := original_lift_eq_of_agree_at w hw hComplete hK hShort hCurv (hβ y)
      (continuous_id.smul continuous_const).continuousOn (hβEq y) (fun _ _ ↦ rfl)
      (hβD y) (hRadD y) (show (1 : ℝ) ∈ Icc 0 1 by simp) he
    exact hu ((hβ0 y).symm.trans (by simpa using hSame (show (0 : ℝ) ∈ Icc 0 1 by simp)))

end WP.V5.Geometry.ConformalNormal.MetricConstruction
