import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingPhysicalModelPrefix
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingOriginalCatalogueConsequences
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingRealEigenmodes

/-! The matched native K.17 states exhaust an initial part of the actual
closed spectrum on each good WP surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w t

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability WP.RandomGeometry WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CutNeighborhood WP.V5.PreassignedCut WP.Geometry.HyperbolicModel FiniteCut
open WP.V5.Spectral WP.V5.Spectral.NativeFullAssembly
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.ActualPointProcessMatching WP.V5.Stage1.LocalizedLowerCount
open WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelSmallSpectrumProof
open WP.V5.Local.CoreSL WP.V5.Spectral.HeckeScalarProof WP.V5.Stage1.SharpCountMatching
open WP.V5.Stage1.CriticalActualGap
open WP.V5.Spectral.ActualConjugation
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators _root_.Topology Classical

private theorem exists_moving_bin {d : ℕ} (b : Fin (d+1) → ℝ) {x : ℝ}
    (hL : b 0 ≤ x) (hU : x < b (Fin.last d)) :
    ∃ i : Fin d, x ∈ Ico (b i.castSucc) (b i.succ) := by
  let S := Finset.univ.filter (fun i : Fin (d+1) => x < b i)
  have hS : S.Nonempty := ⟨Fin.last d,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU⟩⟩
  obtain ⟨j,hj,hMin⟩ := Finset.exists_min_image S Fin.val hS
  have hHi := (Finset.mem_filter.mp hj).2
  have hj₀ : j ≠ 0 := fun h => (h ▸ hHi).not_ge hL
  let i := j.pred hj₀
  have hi : i.succ = j := Fin.succ_pred j hj₀
  refine ⟨i,?_,hi.symm ▸ hHi⟩
  by_contra! h
  have hm := hMin i.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [←hi,Fin.val_succ,Fin.val_castSucc] at hm
  omega

private theorem moving_eigenfamily_exhausts_prefix (μ : Measure ActualOperator.LowEnergy)
    {k : ℕ} (e : Fin k → ActualOperator.LowEnergy) (he : Function.Injective e) (t : ℝ)
    (hPrefix : μ {x | x.val ≤ t} = (k : ℝ≥0∞))
    (hUpper : ∀ i, (e i).val ≤ t) (hEig : ∀ i, 1 ≤ μ {e i}) :
    ∀ x : ActualOperator.LowEnergy, x.val ≤ t → 1 ≤ μ {x} → x ∈ range e := by
  intro x hX hAtom
  by_contra hx
  let S := Finset.univ.image e
  have hS : S.card = k := by rw [Finset.card_image_of_injective _ he]; simp
  have hNot : x ∉ S := by simpa only [S,Finset.mem_image,Finset.mem_univ,true_and,mem_range] using hx
  let U := insert x S
  have hCard : U.card = k+1 := (Finset.card_insert_of_notMem hNot).trans (congrArg (·+1) hS)
  have hSub : (U : Set ActualOperator.LowEnergy) ⊆ {y | y.val ≤ t} := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact hX
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hUpper i
  have hOne (y : ActualOperator.LowEnergy) (hy : y ∈ U) : 1 ≤ μ {y} := by
    rcases Finset.mem_insert.mp hy with rfl | h
    · exact hAtom
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hEig i
  have hTotal : ((k+1 : ℕ) : ℝ≥0∞) ≤ (k : ℝ≥0∞) := calc
    _ = ∑ _y ∈ U, (1 : ℝ≥0∞) := by rw [Finset.sum_const,nsmul_one,hCard]
    _ ≤ ∑ y ∈ U, μ {y} := Finset.sum_le_sum hOne
    _ = μ (⋃ y ∈ U, {y}) := (measure_biUnion_finset (μ:=μ)
      (fun a _ b _ hab => disjoint_singleton.mpr hab) (fun _ _ => measurableSet_singleton _)).symm
    _ ≤ μ {y | y.val ≤ t} := measure_mono (fun y hy => by
      obtain ⟨z,hz,rfl⟩ := mem_iUnion₂.mp hy
      exact hSub hz)
    _ = _ := hPrefix
  exact (Nat.not_succ_le_self k) (by exact_mod_cast hTotal)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,t} G H} {AC : AmbientCurveCompatibility A T}
  {B : SourceBundle A AC.complete_domain} {W : ClassicalWPSource B}

/-- A common initial spectral range is exactly covered by the actual
simple eigenmodes and their finite family of disjoint K.17 trials. -/
def OriginalMovingLocalizedPrefix (hG : SourceGraphCertificates W) (g n : ℕ)
    (X : G.Moduli g n (fun _ => 0)) (j : ℕ) (ε area : ℝ) : Prop :=
  ∃ (hs : WP.Stable g n) (s : ℝ), 0 < s ∧ s < 1/4 ∧
    let Γ := (sourceLift W g n hs X).group
    letI : DiscreteTopology Γ := sourceLift_discrete W g n hs X
    letI : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
    let L := ActualOperator.laplacian Γ (hG g n hs X)
    ∃ (k : ℕ) (o : T.Orbit g n k) (γ : Fin k → H.Primitive g n X) (_hγ : T.orbitMem o X γ),
      j ≤ k ∧
      let B₀ := A.model g n X
      let F := cutClasses B₀.surface (AC.complete_domain g n X) B₀.curves
        (sourceLift W g n hs X) (physicalCut A X γ)
      ∃ z : Fin k → ℍ, (∀ i, z i ∈ cutOpen Γ F) ∧
      let V (i : Fin k) := ambientMap Γ F (z i) '' coreNeighborhood Γ F (z i) (edgeGoodRadius g (cuspScale g n))
      ∃ (e : Fin k → ActualOperator.LowEnergy)
        (p φ : Fin k → ActualOperator.H Γ) (U : Fin k → Set (OrbitSurface Γ)),
        Function.Injective e ∧ Pairwise (fun i l => Disjoint (V i) (V l)) ∧
        range e = {x | 0 < x.val ∧ x.val ≤ s ∧ IsEigenvalue L x.val} ∧
        ∀ i, IsOpen (V i) ∧ MeasurableSet (U i) ∧ U i ⊆ V i ∧
          OrbitSurface.area Γ (V i) ≤ ENNReal.ofReal area ∧
          (∀ᵐ y ∂OrbitSurface.area Γ, y ∉ U i → p i y = 0) ∧
          p i ∈ L.domain ∧ ‖p i‖ = 1 ∧ φ i ∈ eigenspace L (e i).val ∧ ‖φ i‖ = 1 ∧
          actualConjugate Γ (φ i) = φ i ∧
          Module.finrank ℂ (eigenspace L (e i).val) = 1 ∧ ‖p i-φ i‖ ≤ ε ∧
          (∀ v : ActualOperator.H Γ, v ∈ eigenspace L (e i).val → ‖v‖ = 1 →
            actualConjugate Γ v = v → v = φ i ∨ v = -φ i) ∧
          NormalizedTransplantedK17GroundState Γ (V i) g (cuspScale g n)
            (modelEnergy (H.length (γ i))) (H.length (γ i)) (p i) ∧
          |(e i).val-modelEnergy (H.length (γ i))| ≤ ε*(cuspScale g n)^2

private theorem no_model_above_last_bin {g n : ℕ} (X : G.Moduli g n (fun _ => 0))
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (hs : WP.Stable g n) (hc : 0<cuspScale g n) (a b : ℝ) (ha : 0<a) (hab : a≤b)
    (ht : 0<1/4-a*(cuspScale g n)^2)
    (hMatch : movingSourcePrefixCount hG Q g n b X = pantsEnergyCount H X (1/4-b*(cuspScale g n)^2))
    (hVoid : (movingSourceDeficitPoint hG Q g n X).toMeasure {x | b≤x.val} = 0)
    (γ : H.Primitive g n X) (hE : modelEnergy (H.length γ) ≤ 1/4-a*(cuspScale g n)^2)
    (hP : ∃ U : Finset (Fin n), H.planarSide γ = some U ∧ U.card = 2) :
    (1/4-modelEnergy (H.length γ))/(cuspScale g n)^2 < b := by
  let c := cuspScale g n
  let M := movingPhysicalModelPrefixPoint H X a c ha hc ht
  have hbCut : 1/4-b*c^2 < 1/4 := sub_lt_self _ (mul_pos (ha.trans_le hab) (sq_pos_of_pos hc))
  have hEq : M.toMeasure {x | b≤x.val} = 0 := by
    rw [movingPhysicalModelPrefixPoint_closed_tail H X a c ha hc ht b hab]
    rw [movingSourcePrefixCount,dite_eq_left hbCut] at hMatch
    rw [←hMatch,sourcePositiveCountNat_cast W hG Q g n _ hbCut]
    rwa [movingSourceDeficitPoint_upper_tail hG Q g n hs hc] at hVoid
  obtain ⟨x,hx,hAtom⟩ := movingPhysicalModelPrefixPoint_one_le_atom H X a c ha hc ht γ hE hP
  apply lt_of_not_ge
  intro h
  have hx' : x ∈ {x : EdgeDeficit | b≤x.val} := by change b ≤ x.val; rw [hx]; exact h
  have hOne := hAtom.trans (measure_mono (singleton_subset_iff.mpr hx'))
  rw [hEq] at hOne
  exact one_ne_zero (le_antisymm hOne zero_le)

/-- On one original surface, the full isolated physical catalogue and the
matched bin endpoints give one jointly localized eigenmode per waist and
exhaust the entire initial positive spectrum under the bin threshold. -/
theorem actual_moving_localized_prefix_of_matched_bins
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (D : ClassicalBorderedSlices W) (M : HuangBorderedModuliFamily.{u,v,w} G)
    (N : NativeBorderedFamilySource D M) (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    {g n : ℕ} (hs : WP.Stable g n) (hg : 1≤g) (hc : 0<cuspScale g n)
    (X : G.Moduli g n (fun _ => 0))
    (hNC : ¬IsCompact (univ : Set (ActualPDE.Surface (sourceLift W g n hs X).group)))
    {d : ℕ} (b : Fin (d+1) → ℝ) (hb : Monotone b) (ρ ε a : ℝ) (hρ : 0<ρ)
    (ha : 0<a) (hStart : ∀ i,a≤b i-ρ) (hWidth : ∀ i : Fin d,b i.succ-b i.castSucc≤ε)
    (ht : 0<1/4-b (Fin.last d)*(cuspScale g n)^2)
    (hMatch : ∀ (i : Fin (d+1)) (t : ℝ), (t=b i ∨ t=b i-ρ ∨ t=b i+ρ) →
      movingSourcePrefixCount hG Q g n t X = pantsEnergyCount H X (1/4-t*(cuspScale g n)^2))
    (hGood : ¬movingEdgeBinMarginBad b ρ (movingSourceDeficitPoint hG Q g n X))
    (hVoid : (movingSourceDeficitPoint hG Q g n X).toMeasure {x | b (Fin.last d)≤x.val}=0)
    (j : ℕ) (htail : (j : ℝ≥0∞) ≤ (movingSourceDeficitPoint hG Q g n X).toMeasure {x | b 0≤x.val})
    (hErr : let q := (4*Real.sqrt 40*uniformFunnelCutoffConstant)*
      Real.exp (-Real.sqrt a*(2+Real.sqrt (cuspScale g n*Real.log g)))
      let m := Real.sqrt (1-Real.exp (-4*Real.sqrt a))
      4*(q/(ρ*m)) < 1 ∧ 8*(q/(ρ*m)) ≤ ε)
    (area : ℝ) {k : ℕ} (hk : k = pantsEnergyCount H X (1/4-b 0*(cuspScale g n)^2))
    (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (leaf : Fin k → Fin (T.cut o).components) (hLeaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (hDef : ∀ i, modelEnergy (H.length (κ i)) ≤ 1/4-b 0*(cuspScale g n)^2)
    (hArea : ∀ i, 2*Real.pi+H.length (κ i)*Real.sinh (edgeGoodRadius g (cuspScale g n)) ≤ area)
    (hIsolated :
      let l := sourceLift W g n hs X
      let B₀ := A.model g n X
      let F := cutClasses B₀.surface (AC.complete_domain g n X) B₀.curves l (physicalCut A X κ)
      ∀ z : Fin k → ℍ, (∀ i,z i ∈ cutOpen l.group F) →
        (∀ i, sourceImage B₀ (AC.complete_domain g n X) l F (z i) =
          ((Cuts.cut o X κ hκ).piece (leaf i)).point ''
            intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) →
        Function.Injective (jointNeighborhoodProjection l.group (fun _ => F) z
          (fun _ => edgeGoodRadius g (cuspScale g n)))) :
    OriginalMovingLocalizedPrefix (T:=T) (AC:=AC) hG g n X j ε area := by
  let Γ := (sourceLift W g n hs X).group
  let : DiscreteTopology Γ := sourceLift_discrete W g n hs X
  let : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
  let B₀ := A.model g n X
  let F := cutClasses B₀.surface (AC.complete_domain g n X) B₀.curves
    (sourceLift W g n hs X) (physicalCut A X κ)
  let L := ActualOperator.laplacian Γ (hG g n hs X)
  let c := cuspScale g n
  let s := 1/4-b 0*c^2
  let μ := ActualOperator.lowEnergyMeasure Γ (hG g n hs X)
  let err := (4*Real.sqrt 40*uniformFunnelCutoffConstant)*
      Real.exp (-Real.sqrt a*(2+Real.sqrt (c*Real.log g))) /
        (ρ*Real.sqrt (1-Real.exp (-4*Real.sqrt a)))
  have hBase (i : Fin (d+1)) : a≤b i := (hStart i).trans (sub_le_self _ hρ.le)
  have hBdd (i : Fin (d+1)) : b i≤b (Fin.last d) := hb (Fin.le_last i)
  have hsPos : 0 < s := ht.trans_le (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (hBdd 0) (sq_nonneg c)) _)
  have hsLt : s < 1/4 := sub_lt_self _ (mul_pos (ha.trans_le (hBase 0)) (sq_pos_of_pos hc))
  have haCut : s ≤ 1/4-a*c^2 := sub_le_sub_left (mul_le_mul_of_nonneg_right (hBase 0) (sq_nonneg c)) _
  have hNonneg (i : Fin (d+1)) : 0 ≤ 1/4-b i*c^2 :=
    ht.le.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right (hBdd i) (sq_nonneg c)) _)
  have hPlanar := moving_original_marked_pants_planar_sides X T hg o κ hκ leaf hLeaf
  have hBand (i : Fin k) : ∃ u : Fin d, (1/4-modelEnergy (H.length (κ i)))/c^2 ∈
      Ico (b u.castSucc) (b u.succ) := by
    apply exists_moving_bin b
    · apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
      have h := hDef i
      linarith only [h]
    · exact no_model_above_last_bin (AC:=AC) X hG Q hs hc a _ ha (hBase _) (hsPos.trans_le haCut)
        (hMatch (Fin.last d) _ (Or.inl rfl)) hVoid (κ i) ((hDef i).trans haCut) (hPlanar i)
  choose ib hBand using hBand
  obtain ⟨z,hz,hImage,hTrial⟩ := actual_WP_K17_marked_family_of_good_spectral_bins X D M N FF hs03
    T AC Cuts hG Q hs hg hc hNC (B.regularity g n hs X) o κ hκ leaf hLeaf a ha
    (hsPos.trans_le haCut) b hb ρ ε hρ hStart hWidth hNonneg ib hBand hMatch hGood
  have hSmall : 2*err < 1 := by
    have h : 4*err < 1 := hErr.1
    linarith only [h]
  obtain ⟨hDis,hInj,hMode⟩ := hTrial (hIsolated z hz hImage) hSmall
  choose U p φ e hMeas hSub _hArea₁ hSupp hDom hp hBandE hPosE hEnergy hEig hNorm hSimple
    hClose hVArea hGround using hMode
  have hReal (i : Fin k) := actual_real_eigenmode_near_real_trial Γ (hG g n hs X)
    (e i).val (4*err) hErr.1 (p i) (φ i) (hp i)
      (normalized_transplanted_K17_ground_state_real Γ _ g c _ _ (p i) (hGround i)) (hEig i) (hClose i)
  choose ψ hEigR hNormR hReal hApprox using hReal
  have heUpper (i : Fin k) : (e i).val ≤ s :=
    (hBandE i).2.trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (hb (Fin.zero_le _)) (sq_nonneg c)) _)
  have heInj : Function.Injective e := by
    intro i l he
    apply hInj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl|hl
    · have hm := hb (show (ib i).succ ≤ (ib l).castSucc by exact_mod_cast hl)
      have hOrd := sub_le_sub_left (mul_le_mul_of_nonneg_right hm (sq_nonneg c)) (1/4:ℝ)
      have hi := (hBandE i).1
      have hj := (hBandE l).2
      rw [he] at hi
      exact hi.not_ge (hj.trans hOrd)
    · have hm := hb (show (ib l).succ ≤ (ib i).castSucc by exact_mod_cast hl)
      have hOrd := sub_le_sub_left (mul_le_mul_of_nonneg_right hm (sq_nonneg c)) (1/4:ℝ)
      have hi := (hBandE i).2
      have hj := (hBandE l).1
      rw [he] at hi
      exact hj.not_ge (hi.trans hOrd)
  have hEigens (i : Fin k) : IsEigenvalue L (e i).val := by
    intro hBot
    have h := hEig i
    rw [show eigenspace L (e i).val = ⊥ from hBot,Submodule.mem_bot] at h
    have hh := hNorm i
    rw [h,norm_zero] at hh
    exact zero_ne_one hh
  have hAtom (x : ActualOperator.LowEnergy) (hx : 0<x.val) (hEig : IsEigenvalue L x.val) :
      1 ≤ μ {x} := by
    rw [show μ {x} = _ from lowEnergyMeasure_singleton Γ (hG g n hs X) x,ite_eq_left hx]
    exact one_le_extendedDimension_of_ne_bot _ hEig
  have hIdentify : sourcePositiveCount W hG Q g n s X = μ {x | x.val ≤ s} :=
    sourcePositiveCount_of_stable W hG Q g n hs s X
  have hCount : μ {x | x.val ≤ s} = (k : ℝ≥0∞) := by
    have hMatch₀ := hMatch 0 _ (Or.inl rfl)
    change movingSourcePrefixCount hG Q g n (b 0) X = pantsEnergyCount H X s at hMatch₀
    rw [←hk,movingSourcePrefixCount,dite_eq_left hsLt] at hMatch₀
    rw [←hIdentify,←sourcePositiveCountNat_cast W hG Q g n s hsLt X,hMatch₀]
  have hjk : j≤k := by
    rw [movingSourceDeficitPoint_upper_tail hG Q g n hs hc] at htail
    change (j:ℝ≥0∞) ≤ sourcePositiveCount W hG Q g n s X at htail
    rw [hIdentify] at htail
    change (j:ℝ≥0∞) ≤ μ {x | x.val ≤ s} at htail
    rw [hCount] at htail
    exact_mod_cast htail
  refine ⟨hs,s,hsPos,hsLt,k,o,κ,hκ,hjk,z,hz,e,p,ψ,U,heInj,hDis,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨hPosE i,heUpper i,hEigens i⟩
    · rintro ⟨hp,hCut,hEV⟩
      exact moving_eigenfamily_exhausts_prefix μ e heInj s hCount heUpper
        (fun i => hAtom (e i) (hPosE i) (hEigens i)) x hCut (hAtom x hp hEV)
  · intro i
    have hRad : 0 ≤ edgeGoodRadius g c := add_nonneg
      (add_nonneg (div_nonneg (by positivity) hc.le) (inv_nonneg.mpr hc.le)) zero_le_one
    have hN : 0 ≤ H.length (κ i)*Real.sinh (edgeGoodRadius g c) :=
      mul_nonneg (H.length_pos _).le (Real.sinh_nonneg_iff.mpr hRad)
    have hBnd := ((hVArea i).trans_eq (ENNReal.ofReal_add (by positivity) hN).symm).trans
      (ENNReal.ofReal_le_ofReal (hArea i))
    have hOpen := FiniteCut.ambientMap_open Γ F (z i) (coreNeighborhood Γ F (z i) (edgeGoodRadius g c))
      (coreNeighborhood_open Γ F (z i) (edgeGoodRadius g c))
    have hCloseR : ‖p i-ψ i‖ ≤ ε := (hApprox i).trans (by
      have h : 8*err ≤ ε := hErr.2
      linarith only [h])
    have hSign (v : ActualOperator.H Γ) (hv : v ∈ eigenspace L (e i).val) (hu : ‖v‖ = 1)
        (hr : actualConjugate Γ v = v) : v = ψ i ∨ v = -ψ i :=
      actual_real_unit_eigenmode_eq_or_eq_neg Γ (hG g n hs X) (e i).val (hSimple i) (ψ i) v
        (hEigR i) hv (hNormR i) hu (hReal i) hr
    exact ⟨hOpen,hMeas i,hSub i,hBnd,hSupp i,hDom i,hp i,hEigR i,hNormR i,hReal i,hSimple i,
      hCloseR,hSign,hGround i,hEnergy i⟩

end WP.V5.Stage1.LiteralCutTransplant
