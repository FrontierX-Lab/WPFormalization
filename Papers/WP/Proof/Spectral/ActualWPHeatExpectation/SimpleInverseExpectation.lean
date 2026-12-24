import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.OneCurveInverseIntegral

/-! ALL simple one-curve orbits, not just pants or one asymptotic genus
range. Their finite original physical catalogue has integrable inverse-length
sum by the actual one-edge MI source law proved above. -/
noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP WP.External

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (T : MulticurveTopology.{u, v, w, z} G H) {g n : ℕ}

abbrev allSimpleIndex (X : G.Moduli g n (fun _ => 0)) :=
  Sigma fun o : T.Orbit g n 1 => {gamma : Fin 1 → H.Primitive g n X // T.orbitMem o X gamma}

def allSimpleIndexToCurve (X : G.Moduli g n (fun _ => 0)) :
    allSimpleIndex T X → {gamma : H.Primitive g n X // H.simple gamma} :=
  fun j => ⟨j.2.val 0, T.orbit_simple j.1 X j.2.val j.2.property 0⟩

theorem one_orbit_unique (X : G.Moduli g n (fun _ => 0)) (gamma : Fin 1 → H.Primitive g n X)
    (o p : T.Orbit g n 1) (ho : T.orbitMem o X gamma) (hp : T.orbitMem p X gamma) : o = p := by
  obtain ⟨q, _, hq⟩ := T.orbit_partition X gamma (T.orbit_injective o X gamma ho)
    (T.orbit_simple o X gamma ho) (T.orbit_disjoint o X gamma ho)
  exact (hq o ho).trans (hq p hp).symm

theorem allSimpleIndexToCurve_bijective (X : G.Moduli g n (fun _ => 0)) :
    Function.Bijective (allSimpleIndexToCurve T X) := by
  constructor
  · rintro ⟨o, gamma⟩ ⟨p, delta⟩ he
    have hv : gamma.val = delta.val := by
      have h0 : gamma.val 0 = delta.val 0 := congrArg Subtype.val he
      funext i
      rw [Fin.eq_zero i]
      exact h0
    have hop : o = p := one_orbit_unique T X gamma.val o p gamma.property (hv ▸ delta.property)
    subst p
    congr 1
    exact Subtype.ext hv
  · rintro ⟨gamma, hgamma⟩
    obtain ⟨o, ho, _⟩ := T.orbit_partition X (fun _ : Fin 1 => gamma)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => hgamma)
      (fun i j hne => (hne (Subsingleton.elim i j)).elim)
    exact ⟨⟨o, ⟨fun _ => gamma, ho⟩⟩, Subtype.ext rfl⟩

def allSimpleIndexEquiv (X : G.Moduli g n (fun _ => 0)) :
    allSimpleIndex T X ≃ {gamma : H.Primitive g n X // H.simple gamma} :=
  Equiv.ofBijective _ (allSimpleIndexToCurve_bijective T X)

open Classical in
def simpleLengthFamily (X : G.Moduli g n (fun _ => 0)) (R : ℝ) : Finset (H.Primitive g n X) :=
  (H.shortPrimitive X R).filter H.simple

theorem mem_simpleLengthFamily (X : G.Moduli g n (fun _ => 0)) (R : ℝ)
    (gamma : H.Primitive g n X) :
    gamma ∈ simpleLengthFamily (H := H) X R ↔ H.length gamma ≤ R ∧ H.simple gamma := by
  simp only [simpleLengthFamily, Finset.mem_filter, H.mem_shortPrimitive]

def simpleInverseWeight (X : G.Moduli g n (fun _ => 0)) (R : ℝ) : ℝ≥0∞ :=
  ∑ gamma ∈ simpleLengthFamily (H := H) X R, ENNReal.ofReal (1 / H.length gamma)

def simpleInverseSum (X : G.Moduli g n (fun _ => 0)) (R : ℝ) : ℝ :=
  ∑ gamma ∈ simpleLengthFamily (H := H) X R, 1 / H.length gamma

theorem simpleInverseWeight_eq_orbitSum (X : G.Moduli g n (fun _ => 0)) (R : ℝ) :
    simpleInverseWeight (H := H) X R =
      ∑ o : T.Orbit g n 1, T.orbitSum o (inverseOneCurveTest R) X := by
  classical
  let A := {gamma : H.Primitive g n X // H.simple gamma}
  let S : Set A := {gamma | H.length gamma.val ≤ R}
  let f := fun ell : ℝ => ENNReal.ofReal (1 / ell)
  let e : S ≃
      {gamma : H.Primitive g n X // gamma ∈ simpleLengthFamily (H := H) X R} :=
    { toFun := fun gamma => ⟨gamma.val.val,
        (mem_simpleLengthFamily (H := H) X R _).mpr ⟨gamma.property, gamma.val.property⟩⟩
      invFun := fun gamma => ⟨⟨gamma.val,
        ((mem_simpleLengthFamily (H := H) X R _).mp gamma.property).2⟩,
        ((mem_simpleLengthFamily (H := H) X R _).mp gamma.property).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  calc
    _ = ∑' j : allSimpleIndex T X,
        inverseOneCurveTest R (fun _ => H.length (j.2.val 0)) := by
      symm
      rw [ENNReal.tsum_sigma', tsum_fintype]
      rfl
    _ = ∑' gamma : A, inverseOneCurveTest R (fun _ => H.length gamma.val) :=
      (allSimpleIndexEquiv T X).tsum_eq (fun gamma =>
        inverseOneCurveTest R (fun _ => H.length gamma.val))
    _ = ∑' gamma : A, S.indicator (fun gamma => f (H.length gamma.val)) gamma := by
      apply tsum_congr
      intro gamma
      by_cases hg : H.length gamma.val ≤ R
      · rw [indicator_of_mem (show gamma ∈ S from hg)]
        simp only [inverseOneCurveTest, H.length_pos gamma.val, true_and, ite_eq_left hg, f]
      · rw [indicator_of_notMem (show gamma ∉ S from hg)]
        simp only [inverseOneCurveTest, H.length_pos gamma.val, true_and, ite_eq_right hg]
    _ = ∑' gamma : S, f (H.length gamma.val.val) :=
      (tsum_subtype S (fun gamma => f (H.length gamma.val))).symm
    _ = ∑' gamma : {gamma : H.Primitive g n X // gamma ∈ simpleLengthFamily (H := H) X R},
        f (H.length gamma.val) := e.tsum_eq (fun gamma => f (H.length gamma.val))
    _ = _ := by
      rw [tsum_fintype]
      exact (Finset.sum_subtype (simpleLengthFamily (H := H) X R) (fun _ => Iff.rfl)
        (fun gamma => f (H.length gamma))).symm

theorem simpleInverseWeight_toReal (X : G.Moduli g n (fun _ => 0)) (R : ℝ) :
    (simpleInverseWeight (H := H) X R).toReal = simpleInverseSum (H := H) X R := by
  unfold simpleInverseWeight simpleInverseSum
  rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro gamma _
  exact ENNReal.toReal_ofReal (div_nonneg (by norm_num) (H.length_pos gamma).le)

variable (MI : MirzakhaniIntegration G H T)
include MI

theorem simpleInverseWeight_measurable (R : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => simpleInverseWeight (H := H) X R) := by
  have he : (fun X : G.Moduli g n (fun _ => 0) => simpleInverseWeight (H := H) X R) =
      fun X => ∑ o : T.Orbit g n 1, T.orbitSum o (inverseOneCurveTest R) X :=
    funext (fun X => simpleInverseWeight_eq_orbitSum T X R)
  rw [he]
  exact Finset.measurable_sum _ (fun o _ =>
    MI.orbitSum_measurable o _ (inverseOneCurveTest_measurable R))

theorem simpleInverseWeight_integral_finite (hst : Stable g n)
    (hex1 : (g, n) ≠ (1, 1)) (hex2 : (g, n) ≠ (2, 0)) (R : ℝ) :
    (∫⁻ X : G.Moduli g n (fun _ => 0), simpleInverseWeight (H := H) X R
      ∂G.wpMeasure g n (fun _ => 0)) ≠ ⊤ := by
  simp_rw [simpleInverseWeight_eq_orbitSum T]
  rw [lintegral_finsetSum _ (fun o _ =>
    MI.orbitSum_measurable o _ (inverseOneCurveTest_measurable R))]
  exact ENNReal.sum_ne_top.mpr (fun o _ =>
    one_curve_inverse_orbit_integral_finite T MI hst hex1 hex2 o R)

theorem simpleInverseSum_wp_integrable (hst : Stable g n)
    (hex1 : (g, n) ≠ (1, 1)) (hex2 : (g, n) ≠ (2, 0)) (R : ℝ) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => simpleInverseSum (H := H) X R)
      (G.wpMeasure g n (fun _ => 0)) := by
  have h := integrable_toReal_of_lintegral_ne_top
    (simpleInverseWeight_measurable T MI R).aemeasurable
    (simpleInverseWeight_integral_finite T MI hst hex1 hex2 R)
  simpa only [simpleInverseWeight_toReal] using h

end WP.V5.Stage1.RegularizedHeat.HeatExpectation
