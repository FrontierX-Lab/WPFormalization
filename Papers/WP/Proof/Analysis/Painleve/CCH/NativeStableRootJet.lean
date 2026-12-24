import Papers.WP.Proof.Analysis.Painleve.CCH.NativeStableDifference

/-! Exact square-root conjugation of the original scalar difference and the
stable/growing constant-coefficient integrating factors. -/
noncomputable section
namespace WP.Analysis.PainleveNativeStable
open WP.External.PainleveAnalytic PainleveNativeParameter PainleveBorel
open Filter Set
open scoped Topology

def rootJet (d : ℂ → ℂ) (z : ℂ) : Fin 2 → ℂ :=
  ![Complex.sqrt z * d z, Complex.sqrt z * (deriv d z + d z / (2 * z))]

lemma rootJet_hasDerivAt (d : ℂ → ℂ) {z a : ℂ} (hz : z ∈ Complex.slitPlane)
    (ha : AnalyticAt ℂ d z)
    (he : deriv (deriv d) z + deriv d z / z - (1 + a) * d z = 0) :
    HasDerivAt (rootJet d)
      ![rootJet d z 1, (1 + a - 1 / (4 * z ^ 2)) * rootJet d z 0] z := by
  have hz0 := Complex.slitPlane_ne_zero hz
  have hs := principalSqrt_hasDerivAt hz
  rw [principalSqrt_inv hz0] at hs
  have htwo : (2 : ℂ) * z ≠ 0 := mul_ne_zero (by norm_num) hz0
  have hfrac := ha.differentiableAt.hasDerivAt.div ((hasDerivAt_id z).const_mul 2) htwo
  apply hasDerivAt_pi.mpr
  intro i
  fin_cases i
  · change HasDerivAt (fun w => Complex.sqrt w * d w)
      (Complex.sqrt z * (deriv d z + d z / (2 * z))) z
    convert hs.mul ha.differentiableAt.hasDerivAt using 1
    field_simp
    ring
  · change HasDerivAt (fun w => Complex.sqrt w * (deriv d w + d w / (2 * w)))
      ((1 + a - 1 / (4 * z ^ 2)) * (Complex.sqrt z * d z)) z
    convert hs.mul (ha.deriv.differentiableAt.hasDerivAt.add hfrac) using 1
    · funext w
      rfl
    · dsimp only [id_eq, Pi.add_apply, Pi.div_apply, Pi.mul_apply]
      have he' : deriv (deriv d) z = (1 + a) * d z - deriv d z / z := by
        linear_combination he
      rw [he']
      field_simp [hz0]
      ring

def eigenAmplitude (d : ℂ → ℂ) (i : Fin 2) (z : ℂ) : ℂ :=
  if i = 0 then Complex.exp z * (rootJet d z 0 - rootJet d z 1) / 2
  else Complex.exp (-z) * (rootJet d z 0 + rootJet d z 1) / 2

def eigenKernel (d : ℂ → ℂ) (v : ℂ) (i : Fin 2) (z : ℂ) : ℂ :=
  if i = 0 then -(Complex.exp z * v * rootJet d z 0) / 2
  else Complex.exp (-z) * v * rootJet d z 0 / 2

lemma eigenAmplitude_hasDerivAt (d : ℂ → ℂ) {z v : ℂ}
    (hj : HasDerivAt (rootJet d) ![rootJet d z 1, (1 + v) * rootJet d z 0] z)
    (i : Fin 2) : HasDerivAt (eigenAmplitude d i) (eigenKernel d v i z) z := by
  have h0 := hasDerivAt_pi.mp hj (0 : Fin 2)
  have h1 := hasDerivAt_pi.mp hj (1 : Fin 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  fin_cases i
  · have hd := (((hasDerivAt_id z).cexp).mul (h0.sub h1)).div_const 2
    change HasDerivAt (fun w => Complex.exp w *
      (rootJet d w 0 - rootJet d w 1) / 2)
      (-(Complex.exp z * v * rootJet d z 0) / 2) z
    convert hd using 1
    · funext w
      rfl
    · dsimp only [Pi.sub_apply, Pi.mul_apply, id_eq]
      ring
  · have hd := ((((hasDerivAt_id z).neg).cexp).mul (h0.add h1)).div_const 2
    change HasDerivAt (fun w => Complex.exp (-w) *
      (rootJet d w 0 + rootJet d w 1) / 2)
      (Complex.exp (-z) * v * rootJet d z 0 / 2) z
    convert hd using 1
    · funext w
      rfl
    · dsimp only [Pi.add_apply, Pi.mul_apply, Pi.neg_apply, id_eq]
      ring

/-- Real-tail square-root conjugation uses the exact same original difference. -/
theorem nativeDelta_real_root_system (s : Side) (h : ℂ → ℂ) (hn : NativeSmall s h) :
    ∃ R : ℝ, 1 < R ∧ ∀ t : ℝ, R ≤ t →
      HasDerivAt (rootJet (nativeDelta s h))
        ![rootJet (nativeDelta s h) (t : ℂ) 1,
          (1 + nativePotential s h (t : ℂ)) * rootJet (nativeDelta s h) (t : ℂ) 0]
        (t : ℂ) ∧
      ∀ i : Fin 2, HasDerivAt (fun u : ℝ => eigenAmplitude (nativeDelta s h) i (u : ℂ))
        (eigenKernel (nativeDelta s h) (nativePotential s h (t : ℂ)) i (t : ℂ)) t := by
  obtain ⟨R,hR,hb⟩ := nativeDelta_real_equation s h hn
  refine ⟨R,hR,?_⟩
  intro t ht
  obtain ⟨ha,he⟩ := hb t ht
  have ht0 : 0 < t := (zero_lt_one.trans hR).trans_le ht
  have hj := rootJet_hasDerivAt (nativeDelta s h) (real_mem_slitPlane ht0) ha he
  have hv : (1 + (h (t : ℂ) + actualNativeSolution s (t : ℂ)) / 2 -
      1 / (4 * (t : ℂ) ^ 2)) = 1 + nativePotential s h (t : ℂ) := by
    unfold nativePotential
    ring
  rw [hv] at hj
  refine ⟨hj,?_⟩
  intro i
  exact (eigenAmplitude_hasDerivAt (nativeDelta s h) hj i).comp_ofReal

end WP.Analysis.PainleveNativeStable
