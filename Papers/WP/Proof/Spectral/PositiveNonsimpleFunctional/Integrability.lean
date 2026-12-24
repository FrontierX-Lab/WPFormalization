import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Fibre
import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.CapWeights

/-! Actual analytic core under the exact approved narrow intrinsic
classical proposition. The public source theorem supplies that proposition
from its separate ordinary leaf; no broad Huang global interface is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
open scoped BigOperators Topology
universe u v w
namespace WP.V5.Stage1.NonsimpleFunctional
open WP WP.External WP.V5.Spectral WP.V5.Spectral.RetainedProof Set Filter MeasureTheory

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (M : HuangBorderedModuliFamily.{u,v,w} G)
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : WP.V5.Local.Joint.CompleteAmbient A} {B0 : WP.V5.Local.Joint.SourceBundle A hc}
  {W0 : WP.V5.Local.WPSource.ClassicalWPSource B0}
  {Slices : WP.V5.Local.BorderedSource.ClassicalBorderedSlices W0}
  {N : WP.V5.Local.BorderedSource.NativeBorderedFamilySource Slices M}
  (hreg : ClassicalIntrinsicFibreTarget W0 Slices M N)
include hreg

/-- Physical perimeter gives the actual finite length box; it is not an
assumed support property or a cutoff inserted into the functional. -/
theorem rawFibre_zero_off_box (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (L : Fin k→ℝ)
    (hbox : L∉Icc (fun _=>0) (fun _=>2*T)) : rawFibre M a k hs L f T=0 := by
  by_cases hL : ∀i,0<L i
  · have hn : ¬∀i,L i≤2*T := by
      intro hi
      exact hbox ⟨fun i=>(hL i).le,hi⟩
    obtain ⟨i,hi⟩ := not_forall.mp hn
    have hp : L i≤∑j,L j := Finset.single_le_sum (fun j _=>(hL j).le) (Finset.mem_univ i)
    exact (rawFibre_support M hreg a k hs hk f T B hf).1 L ((lt_of_not_ge hi).trans_le hp)
  · exact rawFibre_zero_nonpositive _ a k hs L f T hL

/-- Bound the actual UNNORMALIZED volume-times-fibre on its compact physical
support. Volume is a polynomial from the SAME G, and is never dropped. -/
theorem normalizedFibre_global_bound (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    ∃C : ℝ,0<C ∧ ∀L : Fin k→ℝ,|normalizedFibre M a k hs L f T| ≤ C := by
  have hsource := hreg
  obtain ⟨K,hK,henv⟩ := hsource
  have hT : 0≤T := hf.1
  have hB : 0≤B := hf.2.1
  have hK0 : 0≤K := by linarith
  have hCL : Continuous (carrierBoundaryLengths a : (Fin k→ℝ)→Fin (a+k)→ℝ) := by
    apply continuous_pi
    intro i
    induction i using Fin.addCases with
    | left j => simp only [carrierBoundaryLengths,Fin.append_left];exact continuous_const
    | right j => simp only [carrierBoundaryLengths,Fin.append_right];exact continuous_apply j
  let V : (Fin k→ℝ)→ℝ := fun L =>
    ∑d∈degreeTuples 0 (a+k), geometricBracket (G.classes 0 (a+k)) d *
      ∏i,(carrierBoundaryLengths a L i)^(2*d i)/((4 : ℝ)^(d i)*(2*d i+1).factorial)
  have hV : Continuous V := by
    unfold V
    apply continuous_finsetSum
    intro d _
    apply continuous_const.mul
    apply continuous_finsetProd
    intro i _
    exact (((continuous_apply i).comp hCL).pow _).div_const _
  have hbox : IsCompact (Icc (fun _ : Fin k=> (0 : ℝ)) (fun _=>2*T)) := isCompact_Icc
  obtain ⟨MV,hMV⟩ := hbox.exists_bound_of_continuousOn hV.continuousOn
  let D : ℝ := K*(carrierComplexity 0 a k : ℝ)*(1+T)*Real.exp T*B
  have hD : 0≤D := by dsimp [D];positivity
  let C : ℝ := |(2*Real.pi^2)^(-((a : ℤ)+(k : ℤ)-3))| *max 1 MV*D
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro L
  by_cases hL : ∀i,0<L i
  · by_cases hLb : L∈Icc (fun _=>0) (fun _=>2*T)
    · have hvol : |wpVolume G 0 (a+k) (carrierBoundaryLengths a L)| ≤ max 1 MV := by
        unfold wpVolume
        rw [G.volume_polynomial _ _ _ hs (carrier_boundary_nonneg a k L (fun i=>(hL i).le))]
        have hv : |V L| ≤ MV := by simpa only [Real.norm_eq_abs] using hMV L hLb
        exact hv.trans (le_max_right _ _)
      have havg := ((henv 0 a k hs hk f T B hf).2 L hL).2.1
      change |huangCarrierFibre G M 0 a k hs L f T| ≤ D at havg
      calc
        |normalizedFibre M a k hs L f T| =
            |(2*Real.pi^2)^(-((a : ℤ)+(k : ℤ)-3))| *
              (|wpVolume G 0 (a+k) (carrierBoundaryLengths a L)| *
                |huangCarrierFibre G M 0 a k hs L f T|) := by
          rw [normalizedFibre,rawFibre_eq_volume_mul_average]
          simp only [abs_mul]
        _ ≤ |(2*Real.pi^2)^(-((a : ℤ)+(k : ℤ)-3))| *(max 1 MV*D) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hvol havg (abs_nonneg _) (zero_lt_one.trans_le (le_max_left _ _)).le) (abs_nonneg _)
        _ = C := by dsimp [C];ring
        _ ≤ max 1 C := le_max_right _ _
    · rw [normalizedFibre,rawFibre_zero_off_box M hreg a k hs hk f T B hf L hLb,mul_zero,abs_zero]
      exact zero_le_one.trans (le_max_left _ _)
  · rw [normalizedFibre,rawFibre_zero_nonpositive _ a k hs L f T hL,mul_zero,abs_zero]
    exact zero_le_one.trans (le_max_left _ _)

/-- New outer physical-length integrability follows from the produced actual
support and bound. Fixed-WP fibre integrability is not reproved by this lemma. -/
theorem normalizedFibre_integrable (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Integrable (fun L : Fin k→ℝ => normalizedFibre M a k hs L f T) volume := by
  obtain ⟨C,_hC,hbound⟩ := normalizedFibre_global_bound M hreg a k hs hk f T B hf
  have hm := (normalizedFibre_measurable M hreg a k hs hk f T B hf).aestronglyMeasurable (μ:=volume)
  have hc : IntegrableOn (fun _ : Fin k→ℝ => C) (Icc (fun _=>0) (fun _=>2*T)) volume :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hi : IntegrableOn (fun L : Fin k→ℝ => normalizedFibre M a k hs L f T)
      (Icc (fun _=>0) (fun _=>2*T)) volume := by
    apply hc.mono' (hm.mono_measure Measure.restrict_le_self)
    exact Eventually.of_forall (fun L=>by simpa only [Real.norm_eq_abs] using hbound L)
  apply hi.integrable_of_forall_notMem_eq_zero
  intro L hL
  rw [normalizedFibre,rawFibre_zero_off_box M hreg a k hs hk f T B hf L hL,mul_zero]

/-- One actual cap/Bessel majorant, produced before every positive density.
There are no λ-dependent fixed-WP measures or filling representatives. -/
theorem weightedFibre_integrable (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1≤k)
    (f : ℝ→ℝ) (T B : ℝ) (hf : HuangTest f T B) (lam : ℝ) (hlam : 0<lam) :
    Integrable (fun L : Fin k→ℝ =>
      normalizedFibre M a k hs L f T*capWeight P G lam L) volume := by
  obtain ⟨C,hC,hcap⟩ := capWeight_box_bound P G k (2*T)
  have hdom := (normalizedFibre_integrable M hreg a k hs hk f T B hf).abs.const_mul C
  apply hdom.mono'
    ((normalizedFibre_measurable M hreg a k hs hk f T B hf).mul
      (capWeight_measurable P G lam hlam k)).aestronglyMeasurable
  apply Eventually.of_forall
  intro L
  simp only [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  by_cases hLb : L∈Icc (fun _=>0) (fun _=>2*T)
  · simpa only [mul_comm C] using
      mul_le_mul_of_nonneg_left (hcap lam hlam L hLb) (abs_nonneg (normalizedFibre M a k hs L f T))
  · rw [normalizedFibre,rawFibre_zero_off_box M hreg a k hs hk f T B hf L hLb,mul_zero,abs_zero,zero_mul,mul_zero]

end WP.V5.Stage1.NonsimpleFunctional
