import Papers.WP.Proof.Probability.OriginalWienerVectorBridge
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Candidate for the finite-grid calculation behind whole-path spatial
isotropy. The fixed-time vector isotropy argument is already in
GaussianRadialWiener as a private theorem. -/

noncomputable section

set_option autoImplicit false

open Set Filter MeasureTheory ProbabilityTheory WithLp
open scoped NNReal ENNReal BigOperators

namespace WP.Probability.Wiener

open WP.V5.Brownian.TangentCoding

private abbrev R3 := EuclideanSpace ℝ (Fin 3)
private abbrev W := standardWienerPathLaw.toMeasure
private abbrev P := radialWienerCoordinatesLaw

private theorem nestedRealPi_flatten {I J : Type*} [Fintype I] [Fintype J]
    (μ : I → J → Measure ℝ) [∀ i j, IsProbabilityMeasure (μ i j)] :
    (Measure.pi fun i => Measure.pi (μ i)).map (fun f (p : I × J) => f p.1 p.2) =
      Measure.pi (fun p : I × J => μ p.1 p.2) := by
  classical
  let F (f : I → J → ℝ) (p : I × J) := f p.1 p.2
  have hF : Measurable F := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  apply Eq.symm
  apply Measure.pi_eq
  intro s hs
  change ((Measure.pi fun i => Measure.pi (μ i)).map F) (univ.pi s) = _
  rw [Measure.map_apply hF (.univ_pi hs)]
  have hPre : F ⁻¹' (univ.pi s) = univ.pi (fun i => univ.pi (fun j => s (i,j))) := by
    ext f
    simp only [F,mem_preimage,mem_univ_pi,Prod.forall]
  rw [hPre,Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : I × J => μ p.1 p.2 (s p))).symm

private theorem independentRealTable_transpose {I J : Type*} [Fintype I] [Fintype J]
    (μ : J → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)] :
    (Measure.pi fun _ : I => Measure.pi μ).map (fun f (j : J) (i : I) => f i j) =
      Measure.pi (fun j : J => Measure.pi (fun _ : I => μ j)) := by
  let A := Measure.pi (fun _ : I => Measure.pi μ)
  let B := Measure.pi (fun j : J => Measure.pi (fun _ : I => μ j))
  let F (u : I → J → ℝ) (p : I × J) := u p.1 p.2
  let G (u : J → I → ℝ) (p : J × I) := u p.1 p.2
  let E := MeasurableEquiv.piCongrLeft (fun _ : I × J => ℝ) (Equiv.prodComm J I)
  let H (u : (I × J) → ℝ) (j : J) (i : I) := u (i,j)
  have hF : Measurable F := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hG : Measurable G := measurable_pi_iff.mpr fun p =>
    (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  have hH : Measurable H := measurable_pi_iff.mpr fun j =>
    measurable_pi_iff.mpr fun i => measurable_pi_apply (i,j)
  have hL : A.map F = Measure.pi (fun p : I × J => μ p.2) := nestedRealPi_flatten (fun _ => μ)
  have hR : B.map G = Measure.pi (fun p : J × I => μ p.1) :=
    nestedRealPi_flatten (fun j _ => μ j)
  have hRight : B.map (E ∘ G) = Measure.pi (fun p : I × J => μ p.2) := by
    rw [← Measure.map_map E.measurable hG,hR]
    exact Measure.pi_map_piCongrLeft (Equiv.prodComm J I) (fun p : I × J => μ p.2)
  have he : A.map F = B.map (E ∘ G) := hL.trans hRight.symm
  have h := congrArg (Measure.map H) he
  rw [Measure.map_map hH hF,Measure.map_map hH (E.measurable.comp hG)] at h
  have he' : H ∘ E ∘ G = (id : (J → I → ℝ) → (J → I → ℝ)) := rfl
  rw [he',Measure.map_id] at h
  exact h

private def scalarGridStep {n : ℕ} (τ : Fin (n+1) → ℝ≥0)
    (w : C(ℝ≥0,ℝ)) (i : Fin n) : ℝ :=
  w (τ i.succ)-w (τ i.castSucc)

private theorem measurable_scalarGridStep {n : ℕ} (τ : Fin (n+1) → ℝ≥0) :
    Measurable (scalarGridStep τ) :=
  measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval (τ i.succ)).sub (ContinuousMap.measurable_eval (τ i.castSucc))

private theorem scalarGridStep_law {n : ℕ} (τ : Fin (n+1) → ℝ≥0) (hτ : Monotone τ) :
    W.map (scalarGridStep τ) =
      Measure.pi (fun i : Fin n => gaussianReal 0 (τ i.succ-τ i.castSucc)) := by
  let hW := coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal
  have hm (i : Fin n) : Measurable (fun w => scalarGridStep τ w i) :=
    (measurable_pi_apply i).comp (measurable_scalarGridStep τ)
  have hi : iIndepFun (fun i w => scalarGridStep τ w i) W :=
    hW.hasIndepIncrements n τ hτ
  rw [hi.map_fun_eq_pi_map (fun i => (hm i).aemeasurable)]
  apply congrArg (fun η : Fin n → Measure ℝ => Measure.pi η)
  funext i
  have hle : τ i.castSucc ≤ τ i.succ := hτ (Fin.castSucc_le_succ i)
  have hDist : nndist (τ i.succ:ℝ) (τ i.castSucc:ℝ) = τ i.succ-τ i.castSucc := by
    apply NNReal.eq
    change dist (τ i.succ:ℝ) (τ i.castSucc:ℝ) = _
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle)),NNReal.coe_sub hle]
  have h := (hW.hasLaw_sub (τ i.succ) (τ i.castSucc)).map_eq
  change W.map (fun w : C(ℝ≥0,ℝ) => w (τ i.succ)-w (τ i.castSucc)) =
    gaussianReal 0 (nndist (τ i.succ:ℝ) (τ i.castSucc:ℝ)) at h
  rw [hDist] at h
  exact h

/-- Read the actual vector increments on an ordered deterministic grid. -/
def originalWienerVectorGridStep {n : ℕ} (τ : Fin (n+1) → ℝ≥0)
    (B : RadialWienerCoordinates) (i : Fin n) : R3 :=
  toLp 2 (fun j : Fin 3 => scalarGridStep τ (B j) i)

/-- Independent isotropic vector increments on the original product path
law, before any pinning or radial projection. -/
theorem originalWienerVectorGridStep_law {n : ℕ} (τ : Fin (n+1) → ℝ≥0) (hτ : Monotone τ) :
    P.map (originalWienerVectorGridStep τ) =
      Measure.pi (fun i : Fin n =>
        (Measure.pi (fun _ : Fin 3 => gaussianReal 0 (τ i.succ-τ i.castSucc))).map
          (toLp 2 : (Fin 3 → ℝ) → R3)) := by
  let μ (i : Fin n) := gaussianReal 0 (τ i.succ-τ i.castSucc)
  let R (B : RadialWienerCoordinates) (j : Fin 3) := scalarGridStep τ (B j)
  let S (q : Fin 3 → Fin n → ℝ) (i : Fin n) (j : Fin 3) := q j i
  let V (r : Fin n → Fin 3 → ℝ) (i : Fin n) : R3 := toLp 2 (r i)
  have hR : Measurable R := measurable_pi_iff.mpr fun _ =>
    (measurable_scalarGridStep τ).comp (measurable_pi_apply _)
  have hS : Measurable S := measurable_pi_iff.mpr fun i =>
    measurable_pi_iff.mpr fun j => (measurable_pi_apply i).comp (measurable_pi_apply j)
  have hL : Measurable (toLp 2 : (Fin 3 → ℝ) → R3) :=
    (PiLp.continuous_toLp _ _).measurable
  have hV : Measurable V := measurable_pi_iff.mpr fun i => hL.comp (measurable_pi_apply i)
  have hRaw : P.map R = Measure.pi (fun _ : Fin 3 => Measure.pi μ) := by
    change (Measure.pi (fun _ : Fin 3 => W)).map R = _
    rw [Measure.pi_map_pi (f := fun _ : Fin 3 => scalarGridStep τ)
      (fun _ => (measurable_scalarGridStep τ).aemeasurable),scalarGridStep_law τ hτ]
  change P.map (V ∘ S ∘ R) = _
  rw [← Measure.map_map hV (hS.comp hR), ← Measure.map_map hS hR,hRaw,
    independentRealTable_transpose μ]
  exact Measure.pi_map_pi (fun _ => hL.aemeasurable)

end WP.Probability.Wiener
