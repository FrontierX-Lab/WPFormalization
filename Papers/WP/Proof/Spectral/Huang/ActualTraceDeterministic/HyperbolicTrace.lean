import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.NativeHyperbolicConjugacy
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.HyperbolicClassIndex
import Papers.WP.Proof.Spectral.Huang.ActualTraceDeterministic.FiniteTracePartition
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements

/-! The full signed hyperbolic part of the native periodized trace.
All repetitions and both primitive orientations are retained. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.AmbientSpectral

open WP.V5.Local WP.V5.Local.WPSource WP.V5.Stage1.RegularizedHeat
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FreeLoops Axial Axial.Classification
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.ActualOrientedPrimitive
open WP.V5.Spectral.DetectorProof WP.V5.Spectral.ActualTraceDeterministic
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

variable {Γ : Representation.SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : DiscreteTopology C.lift.group := C.discrete

private theorem source_oriented_repetition_mem (hf : OrbitSurface.area C.lift.group univ ≠ ⊤)
    (T : ℝ) (hT : 0 ≤ T) (p : Primitive C.lift.group × ℕ) :
    p ∈ ((actualRepetitions C.lift.group hf T).product (Finset.univ : Finset Bool)).map
      (repetitionEquiv C.lift.group).toEmbedding ↔
        ((p.2:ℝ)+1)*length C.lift.group p.1 ≤ T := by
  classical
  let e := repetitionEquiv C.lift.group
  constructor
  · intro hp
    obtain ⟨q,hq,he⟩ := Finset.mem_map.mp hp
    change e q = p at he
    rw [←he]
    have hF : (forget C.lift.group (e q).1,(e q).2) = q.1 := forget_repetitionEquiv C.lift.group q
    change (((e q).2:ℝ)+1)*Classes.length C.lift.group (forget C.lift.group (e q).1) ≤ T
    exact (mem_actualRepetitions C.lift.group hf T hT _ _).mp (hF ▸ (Finset.mem_product.mp hq).1)
  · intro hp
    let q := e.symm p
    have he : e q = p := e.apply_symm_apply p
    have hF : (forget C.lift.group p.1,p.2) = q.1 := by
      rw [←he]
      exact forget_repetitionEquiv C.lift.group q
    refine Finset.mem_map.mpr ⟨q, Finset.mem_product.mpr ⟨?_,Finset.mem_univ _⟩, he⟩
    rw [← hF]
    exact (mem_actualRepetitions C.lift.group hf T hT _ _).mpr hp

set_option maxHeartbeats 3000000 in
-- The trace formula sums over the original oriented repetition classes.
/-- Exact signed physical hyperbolic integral, with the original
unoriented primitive normalization after cancellation of the two sheets. -/
theorem source_hyperbolic_trace_unoriented
    (hf : OrbitSurface.area C.lift.group univ ≠ ⊤) (f : ℝ → ℝ)
    (hSmooth : ContDiff ℝ (⊤ : ℕ∞) f) (hComp : HasCompactSupport f)
    (T Y : ℝ) (hT : 0 ≤ T) (hY : Real.exp (T / 2) ≤ Y)
    (hSupp : ∀ u > T, f u = 0) :
    let E := retainedSourceCuspLocus C Y
    let H := {d : C.lift.group | 2 < |Matrix.trace (d:SL(2,ℝ)).val|}
    let K (z : ℍ) := ∑' d : H,
      E.indicator (fun _ => (1:ℝ)) (OrbitSurface.projection C.lift.group z) *
        radialKernel f (dist z (d.val • z))
    IntegrableOn K (OrbitSurface.fundamentalDomain C.lift.group) volume ∧
      (∫ z in OrbitSurface.fundamentalDomain C.lift.group, K z) =
        ∑' p : Classes.Primitive C.lift.group × ℕ,
          Classes.length C.lift.group p.1 /
            Real.sinh ((((p.2:ℝ)+1)*Classes.length C.lift.group p.1)/2) *
              f (((p.2:ℝ)+1)*Classes.length C.lift.group p.1) := by
  intro E H K
  classical
  let U := ((actualRepetitions C.lift.group hf T).product (Finset.univ : Finset Bool)).map
    (repetitionEquiv C.lift.group).toEmbedding
  let R (p : Primitive C.lift.group × ℕ) : Set C.lift.group :=
    {d | ∃ g : C.lift.group, d = g*(deckElement C.lift.group p.1)^(p.2+1)*g⁻¹}
  let F (z : ℍ) (d : C.lift.group) := E.indicator (fun _ => (1:ℝ))
    (OrbitSurface.projection C.lift.group z) * radialKernel f (dist z (d • z))
  let V (p : Primitive C.lift.group × ℕ) :=
    length C.lift.group p.1 / (2 * Real.sinh ((((p.2:ℝ)+1)*length C.lift.group p.1)/2)) *
      f (((p.2:ℝ)+1)*length C.lift.group p.1)
  let J (p : Primitive C.lift.group × ℕ) (z : ℍ) := ∑' d : R p, F z d
  have hClass (p : Primitive C.lift.group × ℕ) (_hp : p ∈ U) : R p ⊆ H := by
    rintro d ⟨g,hg⟩
    change 2 < |Matrix.trace (d:SL(2,ℝ)).val|
    rw [hg, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Axial.trace_conjugate]
    exact source_oriented_positive_power_hyperbolic C.lift.group p.1 p.2
  have hSupport (r : ℝ) (hr : T ≤ r) : radialKernel f r = 0 :=
    radialKernel_zero_outside f T hSupp hr
  have hKey (z : ℍ) (d : C.lift.group) (hd : d ∈ H) (hF : F z d ≠ 0) :
      ∃! p : {p // p ∈ U}, d ∈ R p.val := by
    have hD : dist z (d • z) < T := lt_of_not_ge (fun h =>
      hF (by dsimp only [F]; rw [hSupport _ h,mul_zero]))
    obtain ⟨p,⟨g,hg⟩,hUnique⟩ := source_hyperbolic_conjugacy_key C.lift.group d hd
    have hp : p ∈ U := by
      apply (source_oriented_repetition_mem C hf T hT p).mpr
      have h := source_hyperbolic_power_length_le_displacement C.lift.group p.1 p.2 g z
      rw [← hg] at h
      exact h.trans hD.le
    refine ⟨⟨p,hp⟩,⟨g,hg⟩,?_⟩
    intro q hq
    exact Subtype.ext (hUnique q.val hq)
  have hTerms (z : ℍ) : K z = ∑ p ∈ U, J p z := by
    have hF : (Function.support (F z)).Finite :=
      (finite_bounded_deck_displacement C.lift.group z T).subset (fun d hd => by
        change dist z ((d : SL(2,ℝ)) • z) ≤ T
        apply le_of_not_gt
        intro hOut
        have hBound : T ≤ dist z (d • z) := hOut.le
        exact hd (by dsimp only [F]; rw [hSupport _ hBound,mul_zero]))
    exact tsum_eq_finite_classes (F z) hF H U R hClass (hKey z)
  have hRow (p : Primitive C.lift.group × ℕ) (_hp : p ∈ U) :
      IntegrableOn (J p) (OrbitSurface.fundamentalDomain C.lift.group) volume ∧
        (∫ z in OrbitSurface.fundamentalDomain C.lift.group, J p z) = V p := by
    have h := source_hyperbolic_power_conjugacy_integral C f hSmooth hComp T Y hY hSupp
      (deckElement C.lift.group p.1) (source_orientedDeck_hyperbolic C.lift.group p.1)
      (source_orientedDeck_primitive C.lift.group p.1) (p.2+1) (Nat.succ_pos p.2)
    have hV : (translationLength (deckElement C.lift.group p.1:SL(2,ℝ))) /
        (2*Real.sinh ((((p.2+1:ℕ):ℝ)*translationLength
          (deckElement C.lift.group p.1:SL(2,ℝ)))/2)) *
            f ((((p.2+1:ℕ):ℝ))*translationLength (deckElement C.lift.group p.1:SL(2,ℝ))) = V p := by
      simp only [V, source_orientedDeck_length,Nat.cast_add,Nat.cast_one]
    rw [← hV]
    exact h
  have hTail (p : Primitive C.lift.group × ℕ) (hp : p ∉ U) : V p = 0 := by
    have h := lt_of_not_ge (fun h => hp
      ((source_oriented_repetition_mem C hf T hT p).mpr h))
    simp only [V, hSupp _ h, mul_zero]
  have hSum : IntegrableOn (fun z => ∑ p ∈ U, J p z)
      (OrbitSurface.fundamentalDomain C.lift.group) volume :=
    integrable_finsetSum U (fun p hp => (hRow p hp).1)
  refine ⟨hSum.congr_fun (fun z _ => (hTerms z).symm)
    (OrbitSurface.measurable_fundamentalDomain C.lift.group), ?_⟩
  calc
    _ = ∫ z in OrbitSurface.fundamentalDomain C.lift.group, ∑ p ∈ U, J p z :=
      setIntegral_congr_fun (OrbitSurface.measurable_fundamentalDomain C.lift.group)
        (fun z _ => hTerms z)
    _ = ∑ p ∈ U, ∫ z in OrbitSurface.fundamentalDomain C.lift.group, J p z :=
      integral_finsetSum U (fun p hp => (hRow p hp).1)
    _ = ∑ p ∈ U, V p := Finset.sum_congr rfl (fun p hp => (hRow p hp).2)
    _ = ∑' p, V p := (tsum_eq_sum hTail).symm
    _ = _ := bounded_support_real_source C.lift.group hf T hT f hSupp

end WP.V5.AmbientSpectral
