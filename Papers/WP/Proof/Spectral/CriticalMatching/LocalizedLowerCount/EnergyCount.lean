import Papers.WP.Proof.Spectral.CriticalMatching.GoodPantsLowerCount.EnergyWindow
import Papers.WP.Proof.RandomGeometry.PantsCounts
import Mathlib.Topology.Order.IntermediateValue

/-! The source Z_X(a) counts ACTUAL unoriented two-cusp waists by their
literal model energy. Finiteness and the physical prefix dictionary are proved;
no process law or numerical cutoff is assumed. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v w
namespace WP.V5.Stage1.LocalizedLowerCount
open Set Filter MeasureTheory WP.External
open WP.V5.Task2.CriticalMoving.Next WP.V5.Stage1.GoodPantsLowerCount
open scoped Topology ENNReal
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  (H:HyperbolicCurveGeometry.{u,v,w} G){g n:ℕ}

def pantsEnergyCount (X:G.Moduli g n (fun _=>0)) (a:ℝ) : ℕ :=
  Nat.card {γ:H.Primitive g n X // modelEnergy (H.length γ) ≤ a  ∧
    ∃U:Finset (Fin n),H.planarSide γ=some U  ∧  U.card=2}

/-- A source threshold strictly between zero and the quarter has one positive
physical waist cutoff. It is derived from the SAME actual Hecke function. -/
theorem modelEnergy_prefix_cutoff (a:ℝ)(ha:0 < a)(ha4:a < 1/4) :
    ∃S:ℝ,0 < S  ∧  modelEnergy S=a  ∧  ∀s:ℝ,0 ≤ s → (modelEnergy s ≤ a ↔ s ≤ S) := by
  have he:∀ᶠs:ℝ in atTop,a < modelEnergy s :=
    modelEnergy_tendsto_quarter.eventually (eventually_gt_nhds ha4)
  obtain ⟨M,hM⟩:=eventually_atTop.1 he
  let U:=max M 1
  have hU:0 < U:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hUa:a < modelEnergy U:=hM U (le_max_left _ _)
  obtain ⟨S,hS,hSa⟩:=intermediate_value_Icc hU.le
    (modelEnergy_continuousOn.mono (fun _ h=>h.1))
    (show a ∈ Icc (modelEnergy 0) (modelEnergy U) by
      rw [modelEnergy_at_zero];exact ⟨ha.le,hUa.le⟩)
  have hSpos:0 < S:=by
    by_contra h
    have hS0:S=0:=le_antisymm (le_of_not_gt h) hS.1
    rw [hS0,modelEnergy_at_zero] at hSa
    exact ne_of_gt ha hSa.symm
  refine ⟨S,hSpos,hSa,?_⟩
  intro s hs
  constructor
  · intro hsa
    by_contra h
    have hlt:=modelEnergy_strictMonoOn hSpos.le hs (lt_of_not_ge h)
    rw [hSa] at hlt
    exact (not_lt_of_ge hsa) hlt
  · intro hsS
    rw [←hSa]
    exact modelEnergy_strictMonoOn.monotoneOn hs hSpos.le hsS

lemma pantsEnergyCount_eq_prefix (X:G.Moduli g n (fun _=>0)) (a S:ℝ)
    (hS:∀s:ℝ,0 ≤ s → (modelEnergy s ≤ a ↔ s ≤ S)) :
    pantsEnergyCount H X a=H.pantsCount X S := by
  change Nat.card _=Nat.card _
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun γ=>and_congr (hS _ (H.length_pos γ).le) Iff.rfl)

lemma pantsEnergyCount_finite (X:G.Moduli g n (fun _=>0)) (a:ℝ)(ha:0 < a)(ha4:a < 1/4) :
    Finite {γ:H.Primitive g n X // modelEnergy (H.length γ) ≤ a  ∧
      ∃U:Finset (Fin n),H.planarSide γ=some U  ∧  U.card=2} := by
  obtain ⟨S,_hS,_hSa,h⟩:=modelEnergy_prefix_cutoff a ha ha4
  let f : {γ:H.Primitive g n X // modelEnergy (H.length γ) ≤ a  ∧
      ∃U:Finset (Fin n),H.planarSide γ=some U  ∧  U.card=2} →
      {γ:H.Primitive g n X // γ ∈ H.shortPrimitive X S} :=
    fun γ=>⟨γ.val,(H.mem_shortPrimitive X S _).2 ((h _ (H.length_pos γ.val).le).1 γ.property.1)⟩
  apply Finite.of_injective f
  intro x y he
  apply Subtype.ext
  have hv:=congrArg Subtype.val he
  change x.val=y.val at hv
  exact hv

lemma pantsEnergyCount_measurable (a:ℝ)(ha:0 < a)(ha4:a < 1/4) :
    Measurable (fun X:G.Moduli g n (fun _=>0)=>pantsEnergyCount H X a) := by
  obtain ⟨S,_hS,_hSa,h⟩:=modelEnergy_prefix_cutoff a ha ha4
  have he:(fun X:G.Moduli g n (fun _=>0)=>pantsEnergyCount H X a)=
      (fun X=>H.pantsCount X S):=funext (fun X=>pantsEnergyCount_eq_prefix H X a S h)
  rw [he]
  exact H.measurable_pantsCount S

end WP.V5.Stage1.LocalizedLowerCount
