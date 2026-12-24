import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.WPMovingBinSeparation
import Papers.WP.Proof.Probability.FinitePoissonPointMeasure
import Papers.WP.Proof.RandomGeometry.PantsOrbitPartition
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingTrialScales
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalLeafMovingCount

/-! The literal finite physical model on an original WP surface. This
keeps one model atom for each genuine planar two-cusp waist above the
positive deficit cutoff, including coincident numerical energies. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LiteralCutTransplant

open Set Filter MeasureTheory WP.Probability
open WP.External WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next WP.V5.Task2.CriticalMoving.Wrappers
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.SharpCountMatching WP.V5.Stage1.CriticalMovingNumerics
open WP.V5.Spectral.HeckeScalarProof WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.Geometry.HyperbolicModel WP.V5.Spectral.FunnelModes WP.V5.Spectral.FunnelSmallSpectrumProof
open scoped ENNReal UpperHalfPlane _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) {g n : ℕ}
  (X : G.Moduli g n (fun _ => 0))

private abbrev ModelPants (t : ℝ) :=
  {γ : H.Primitive g n X // modelEnergy (H.length γ) ≤ t ∧
    ∃ U : Finset (Fin n), H.planarSide γ = some U ∧ U.card=2}

def originalPantsDeficit (c : ℝ) (hc : 0<c) (t : ℝ) (ht : t<1/4)
    (γ : ModelPants H X t) : EdgeDeficit :=
  ⟨(1/4-modelEnergy (H.length γ.val))/c^2,
    div_pos (sub_pos.mpr (γ.property.1.trans_lt ht)) (sq_pos_of_pos hc)⟩

private abbrev modelEnergyCutoff (a c : ℝ) := (1/4:ℝ)-a*c^2

private theorem modelEnergyCutoff_lt (a c : ℝ) (ha : 0<a) (hc : 0<c) :
    modelEnergyCutoff a c < 1/4 := sub_lt_self _ (mul_pos ha (sq_pos_of_pos hc))

/-- The actual model catalogue is restricted to the fixed lower deficit
cutoff. Its numerical points are indexed by physical pants, not by distinct
values of the waist length or the model energy. -/
def movingPhysicalModelPrefixPoint (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (ht : 0<1/4-a*c^2) : PointMeasure EdgeDeficit :=
  let t := modelEnergyCutoff a c
  let hlt := modelEnergyCutoff_lt a c ha hc
  letI : Finite (ModelPants H X t) := pantsEnergyCount_finite H X t ht hlt
  letI : Fintype (ModelPants H X t) := Fintype.ofFinite _
  finiteSamplePointMeasure (originalPantsDeficit H X c hc t hlt ∘
    (Fintype.equivFin (ModelPants H X t)).symm)

/-- A closed tail above the original catalogue cutoff counts exactly the
same physical pants as (K.19). -/
theorem movingPhysicalModelPrefixPoint_closed_tail (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (ht : 0<1/4-a*c^2) (b : ℝ) (hab : a≤b) :
    (movingPhysicalModelPrefixPoint H X a c ha hc ht).toMeasure {x | b≤x.val} =
      (pantsEnergyCount H X (1/4-b*c^2) : ℝ≥0∞) := by
  classical
  let t := modelEnergyCutoff a c
  let hlt := modelEnergyCutoff_lt a c ha hc
  let : Finite (ModelPants H X t) := pantsEnergyCount_finite H X t ht hlt
  let : Fintype (ModelPants H X t) := Fintype.ofFinite _
  let C := ModelPants H X t
  let S : Set EdgeDeficit := {x | b≤x.val}
  let f := originalPantsDeficit H X c hc t hlt
  let e := (Fintype.equivFin C).symm
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_subtype_coe
  have ht' : modelEnergyCutoff b c ≤ t := by
    have h := mul_le_mul_of_nonneg_right hab (sq_nonneg c)
    dsimp only [modelEnergyCutoff,t]
    linarith
  have hmem (γ : C) : f γ ∈ S ↔ modelEnergy (H.length γ.val) ≤ modelEnergyCutoff b c := by
    change b≤(1/4-modelEnergy (H.length γ.val))/c^2 ↔ _
    rw [le_div_iff₀ (sq_pos_of_pos hc)]
    dsimp only [modelEnergyCutoff]
    constructor <;> intro h <;> linarith only [h]
  let p := fun γ : C => f γ ∈ S
  let r : {γ : C // p γ} ≃ ModelPants H X (modelEnergyCutoff b c) :=
    { toFun := fun γ => ⟨γ.val.val,(hmem γ.val).mp γ.property,γ.val.property.2⟩
      invFun := fun γ => ⟨⟨γ.val,γ.property.1.trans ht',γ.property.2⟩,(hmem _).mpr γ.property.1⟩
      left_inv := fun γ => by apply Subtype.ext; apply Subtype.ext; rfl
      right_inv := fun γ => by apply Subtype.ext; rfl }
  change (∑ i : Fin (Fintype.card C),Measure.dirac (f (e i))) S = _
  rw [Measure.finsetSum_apply]
  calc
    _ = ∑ γ : C, (Measure.dirac (f γ)) S := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ γ : C, if p γ then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro γ _
      rw [Measure.dirac_apply' _ hS]
      rfl
    _ = (Fintype.card {γ : C // p γ} : ℝ≥0∞) := by
      rw [Fintype.card_subtype,←Finset.sum_filter]
      simp
    _ = _ := by
      exact_mod_cast ((Nat.card_eq_fintype_card (α := {γ : C // p γ})).symm.trans (Nat.card_congr r))

/-- A genuine member of this same physical catalogue gives a model atom
with its true numerical deficit, even if other waists have the same energy. -/
theorem movingPhysicalModelPrefixPoint_one_le_atom (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (ht : 0<1/4-a*c^2)
    (γ : H.Primitive g n X) (hγ : modelEnergy (H.length γ) ≤ 1/4-a*c^2)
    (hs : ∃ U : Finset (Fin n), H.planarSide γ=some U ∧ U.card=2) :
    ∃ x : EdgeDeficit, x.val=(1/4-modelEnergy (H.length γ))/c^2 ∧
      1 ≤ (movingPhysicalModelPrefixPoint H X a c ha hc ht).toMeasure {x} := by
  classical
  let t := modelEnergyCutoff a c
  let hlt := modelEnergyCutoff_lt a c ha hc
  let : Finite (ModelPants H X t) := pantsEnergyCount_finite H X t ht hlt
  let : Fintype (ModelPants H X t) := Fintype.ofFinite _
  let f := originalPantsDeficit H X c hc t hlt
  let e := Fintype.equivFin (ModelPants H X t)
  let j := e ⟨γ,hγ,hs⟩
  let x := f ⟨γ,hγ,hs⟩
  refine ⟨x,rfl,?_⟩
  change 1 ≤ (∑ i,Measure.dirac (f (e.symm i))) {x}
  rw [Measure.finsetSum_apply]
  have he : (Measure.dirac (f (e.symm j))) {x} = 1 := by
    have hj : f (e.symm j)=x := congrArg f (e.symm_apply_apply ⟨γ,hγ,hs⟩)
    rw [hj,Measure.dirac_apply_of_mem (mem_singleton x)]
  rw [←he]
  exact Finset.single_le_sum (f := fun i => (Measure.dirac (f (e.symm i))) {x})
    (fun _ _ => zero_le) (Finset.mem_univ j)

/-- Two distinct physical waists in the same bin contribute at least two
counts even when their numerical model energies agree. -/
theorem movingPhysicalModelPrefixPoint_two_le_bin_of_distinct (a c : ℝ) (ha : 0<a) (hc : 0<c)
    (ht : 0<1/4-a*c^2) (S : Set EdgeDeficit)
    (γ δ : ModelPants H X (1/4-a*c^2)) (hNe : γ≠δ)
    (hγ : originalPantsDeficit H X c hc _ (modelEnergyCutoff_lt a c ha hc) γ∈S)
    (hδ : originalPantsDeficit H X c hc _ (modelEnergyCutoff_lt a c ha hc) δ∈S) :
    (2:ℝ≥0∞) ≤ (movingPhysicalModelPrefixPoint H X a c ha hc ht).toMeasure S := by
  classical
  let t := modelEnergyCutoff a c
  let hlt := modelEnergyCutoff_lt a c ha hc
  let : Finite (ModelPants H X t) := pantsEnergyCount_finite H X t ht hlt
  let : Fintype (ModelPants H X t) := Fintype.ofFinite _
  let e := Fintype.equivFin (ModelPants H X t)
  let f := originalPantsDeficit H X c hc t hlt
  let W (i : Fin (Fintype.card (ModelPants H X t))) := (Measure.dirac (f (e.symm i))) S
  have hwt (x : ModelPants H X t) (hx : f x∈S) : W (e x) = 1 := by
    dsimp only [W]
    rw [e.symm_apply_apply,Measure.dirac_apply_of_mem hx]
  have hI : e γ≠e δ := e.injective.ne hNe
  have hLe : (∑ i ∈ ({e γ,e δ} : Finset (Fin (Fintype.card (ModelPants H X t)))),W i) ≤ ∑ i,W i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => zero_le)
  change 2 ≤ (∑ i,Measure.dirac (f (e.symm i))) S
  rw [Measure.finsetSum_apply]
  rw [Finset.sum_pair hI,hwt γ hγ,hwt δ hδ,one_add_one_eq_two] at hLe
  exact hLe

variable {H} {A : AmbientRealization H} {hc₀ : CompleteAmbient A}
  {B : SourceBundle A hc₀} {W : ClassicalWPSource B}

/-- The literal count equality in (K.19) is precisely equality between
this physical model tail and the full multiplicity count in the same
surface's actual closed Laplacian. -/
theorem movingPhysicalModelPrefixPoint_closed_tail_eq_actual_of_K19
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (hs : WP.Stable g n) (hc : 0<cuspScale g n) (a b : ℝ) (ha : 0<a) (hab : a≤b)
    (ht : 0<1/4-a*(cuspScale g n)^2)
    (hMatch : movingSourcePrefixCount hG Q g n b X =
      pantsEnergyCount H X (1/4-b*(cuspScale g n)^2)) :
    let Γ := (sourceLift W g n hs X).group
    letI : DiscreteTopology Γ := sourceLift_discrete W g n hs X
    letI : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
    ActualOperator.lowEnergyMeasure Γ (hG g n hs X) {e | e.val ≤ 1/4-b*(cuspScale g n)^2} =
      (movingPhysicalModelPrefixPoint H X a (cuspScale g n) ha hc ht).toMeasure {x | b≤x.val} := by
  dsimp only
  let t := 1/4-b*(cuspScale g n)^2
  let Γ := (sourceLift W g n hs X).group
  let : DiscreteTopology Γ := sourceLift_discrete W g n hs X
  let : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
  have ht' : t<1/4 := modelEnergyCutoff_lt b _ (ha.trans_le hab) hc
  rw [movingSourcePrefixCount,dite_eq_left ht'] at hMatch
  have hP : sourcePositiveCount W hG Q g n t X =
      ActualOperator.lowEnergyMeasure Γ (hG g n hs X) {e | e.val ≤ t} :=
    sourcePositiveCount_of_stable W hG Q g n hs t X
  rw [movingPhysicalModelPrefixPoint_closed_tail H X a _ ha hc ht b hab,←hP,
    ←sourcePositiveCountNat_cast W hG Q g n t ht' X,hMatch]

/-- Equality of the actual (K.19) counts on the finite bin and margin
endpoints transfers the entire good-bin event from the actual spectrum
to the same physical model. No independent model event is assumed. -/
theorem moving_physical_good_bins_iff_actual_of_matching_endpoints
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (hs : WP.Stable g n) (hc : 0<cuspScale g n) (a : ℝ) (ha : 0<a)
    (ht : 0<1/4-a*(cuspScale g n)^2)
    {d : ℕ} (b : Fin (d+1) → ℝ) (ρ : ℝ) (hρ : 0≤ρ) (hB : Monotone b)
    (hStart : ∀ j,a≤b j-ρ)
    (hMatch : ∀ (j : Fin (d+1)) (t : ℝ), (t=b j ∨ t=b j-ρ ∨ t=b j+ρ) →
      movingSourcePrefixCount hG Q g n t X = pantsEnergyCount H X (1/4-t*(cuspScale g n)^2)) :
    movingEdgeBinMarginBad b ρ (movingPhysicalModelPrefixPoint H X a (cuspScale g n) ha hc ht) ↔
      movingEdgeBinMarginBad b ρ (movingSourceDeficitPoint hG Q g n X) := by
  let c := cuspScale g n
  let M := movingPhysicalModelPrefixPoint H X a c ha hc ht
  let A := movingSourceDeficitPoint hG Q g n X
  let Tail (t : ℝ) : Set EdgeDeficit := {x | t≤x.val}
  have hTail (j t) (hj : t=b j ∨ t=b j-ρ ∨ t=b j+ρ) (ha' : a≤t) :
      M.toMeasure (Tail t) = A.toMeasure (Tail t) := by
    change M.toMeasure {x | t≤x.val} = A.toMeasure {x | t≤x.val}
    let T := 1/4-t*c^2
    have ht' : T<1/4 := modelEnergyCutoff_lt t c (ha.trans_le ha') hc
    have he := hMatch j t hj
    rw [movingSourcePrefixCount,dite_eq_left ht'] at he
    rw [movingPhysicalModelPrefixPoint_closed_tail H X a c ha hc ht t ha',
      movingSourceDeficitPoint_upper_tail hG Q g n hs hc t X,
      ←sourcePositiveCountNat_cast W hG Q g n T ht' X,he]
  have hBin (j k) (u v : ℝ) (hU : u=b j ∨ u=b j-ρ ∨ u=b j+ρ)
      (hV : v=b k ∨ v=b k-ρ ∨ v=b k+ρ) (ha' : a≤u) (huv : u≤v) :
      M.toMeasure {x | u≤x.val ∧ x.val<v} = A.toMeasure {x | u≤x.val ∧ x.val<v} := by
    have hMo : Tail v ⊆ Tail u := fun _ h => huv.trans h
    have hVmeas : MeasurableSet (Tail v) := measurableSet_le measurable_const measurable_subtype_coe
    have hFin : M.toMeasure (Tail v) ≠ ∞ := by
      change M.toMeasure {x | v≤x.val} ≠ ∞
      rw [movingPhysicalModelPrefixPoint_closed_tail H X a c ha hc ht v (ha'.trans huv)]
      exact ENNReal.natCast_ne_top _
    have hFin' : A.toMeasure (Tail v) ≠ ∞ := (hTail k v hV (ha'.trans huv)) ▸ hFin
    have hDiff : {x : EdgeDeficit | u≤x.val ∧ x.val<v} = Tail u \ Tail v := by
      ext x
      exact and_congr Iff.rfl not_le.symm
    rw [hDiff,measure_sdiff hMo hVmeas.nullMeasurableSet hFin,
      measure_sdiff hMo hVmeas.nullMeasurableSet hFin',hTail j u hU ha',hTail k v hV (ha'.trans huv)]
  have hCut (j : Fin d) := hBin j.castSucc j.succ (b j.castSucc) (b j.succ)
    (Or.inl rfl) (Or.inl rfl) ((hStart j.castSucc).trans (sub_le_self _ hρ))
    (hB (by change j.val≤j.val+1; omega))
  have hMarg (j : Fin (d+1)) := hBin j j (b j-ρ) (b j+ρ)
    (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) (hStart j) (by linarith only [hρ])
  change movingEdgeBinMarginBad b ρ M ↔ movingEdgeBinMarginBad b ρ A
  simp only [movingEdgeBinMarginBad,hCut,hMarg]

/-- The pointwise common-bin step on the actual WP spectrum and the actual
physical pants catalogue. The two (K.19) equalities concern the same
surface, and the native cutoff is centered at this original waist. -/
theorem actual_K17_original_pants_bin_eigenfunction
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (hs : WP.Stable g n) (hc : 0<cuspScale g n) (a : ℝ) (ha : 0<a)
    (ht : 0<1/4-a*(cuspScale g n)^2)
    {d : ℕ} (b : Fin (d+1) → ℝ) (i : Fin d) (ρ η : ℝ) (hρ : 0<ρ)
    (hLower : a ≤ b i.castSucc) (hWidth : b i.succ-b i.castSucc≤η)
    (hNonneg : 0 ≤ 1/4-b i.succ*(cuspScale g n)^2)
    (hGood : ¬movingEdgeBinMarginBad b ρ
      (movingPhysicalModelPrefixPoint H X a (cuspScale g n) ha hc ht))
    (γ : H.Primitive g n X) (hγ : ∃ U : Finset (Fin n), H.planarSide γ=some U ∧ U.card=2)
    (hx : (1/4-modelEnergy (H.length γ))/(cuspScale g n)^2 ∈ Ico (b i.castSucc) (b i.succ))
    (hMatch₀ : movingSourcePrefixCount hG Q g n (b i.castSucc) X =
      pantsEnergyCount H X (1/4-b i.castSucc*(cuspScale g n)^2))
    (hMatch₁ : movingSourcePrefixCount hG Q g n (b i.succ) X =
      pantsEnergyCount H X (1/4-b i.succ*(cuspScale g n)^2)) :
    let Γ := (sourceLift W g n hs X).group
    letI : DiscreteTopology Γ := sourceLift_discrete W g n hs X
    letI : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
    let c := cuspScale g n
    let β := modelEnergy (H.length γ)
    ∀ [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
      (_hnc : ¬IsCompact (univ : Set (ActualPDE.Surface Γ)))
      (V : Set (OrbitSurface Γ)) (w : ℝ) (_hTrial : ActualNativeMovingFunnelTrial Γ V g c a β w),
    let K := 4 * Real.sqrt 40 * uniformFunnelCutoffConstant
    let q := K * Real.exp (-Real.sqrt a * (2 + Real.sqrt (c * Real.log g)))
    let m := Real.sqrt (1-Real.exp (-4*Real.sqrt a))
    2*(q/(ρ*m)) < 1 →
    ∃ (U : Set (OrbitSurface Γ)) (p φ : ActualOperator.H Γ) (e : ActualOperator.LowEnergy),
      MeasurableSet U ∧ U ⊆ V ∧
      OrbitSurface.area Γ U ≤ ENNReal.ofReal (2*Real.pi) +
        ENNReal.ofReal (w * Real.sinh (edgeRadius g c+edgeTransition c)) ∧
      (∀ᵐ x ∂OrbitSurface.area Γ, x ∉ U → p x=0) ∧
      p ∈ (ActualOperator.laplacian Γ (hG g n hs X)).domain ∧ ‖p‖ = 1 ∧
      e.val ∈ Ioc (1/4-b i.succ*c^2) (1/4-b i.castSucc*c^2) ∧
      0 < e.val ∧ |e.val-β| ≤ η*c^2 ∧
      φ ∈ eigenspace (ActualOperator.laplacian Γ (hG g n hs X)) e.val ∧ ‖φ‖ = 1 ∧
      Module.finrank ℂ (eigenspace (ActualOperator.laplacian Γ (hG g n hs X)) e.val) = 1 ∧
      ‖p-φ‖ ≤ 4*(q/(ρ*m)) ∧
      OrbitSurface.area Γ V ≤ ENNReal.ofReal (2*Real.pi) + ENNReal.ofReal (w*Real.sinh (edgeGoodRadius g c)) ∧
      NormalizedTransplantedK17GroundState Γ V g c β w p := by
  dsimp only
  intro hFin hnc V w hTrial hSmall
  let Γ := (sourceLift W g n hs X).group
  let : DiscreteTopology Γ := sourceLift_discrete W g n hs X
  let : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
  let : IsFiniteMeasure (ActualPDE.surfaceArea Γ) := hFin
  let c := cuspScale g n
  let β := modelEnergy (H.length γ)
  let ξ := movingPhysicalModelPrefixPoint H X a c ha hc ht
  have hDef : β ≤ 1/4-a*c^2 := by
    have hA : a≤(1/4-β)/c^2 := hLower.trans hx.1
    have hB := (le_div_iff₀ (sq_pos_of_pos hc)).mp hA
    linarith only [hB]
  obtain ⟨x,hxNum,hxAtom⟩ := movingPhysicalModelPrefixPoint_one_le_atom H X a c ha hc ht γ hDef hγ
  have hxBin : x.val ∈ Ico (b i.castSucc) (b i.succ) := hxNum.symm ▸ hx
  have hM₀ := movingPhysicalModelPrefixPoint_closed_tail_eq_actual_of_K19 X hG Q hs hc a _ ha hLower ht hMatch₀
  have hM₁ := movingPhysicalModelPrefixPoint_closed_tail_eq_actual_of_K19 X hG Q hs hc a _ ha
    (hLower.trans (hx.1.trans hx.2.le)) ht hMatch₁
  exact actual_native_K17_good_bin_eigenfunction Γ (hG g n hs X) hnc V g c a β w hc ha
    b i ρ η hρ hLower hWidth hNonneg ξ hGood x hxAtom hxBin hxNum hM₀ hM₁ hTrial hSmall

open WP.RandomGeometry WP.V5.Spectral WP.External.ShortActualCutRealizationGeometry WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.BorderedSource WP.V5.Local.CoreSL
open WP.V5.PreassignedCut WP.V5.Stage1.CoherentLift WP.V5.Stage1.CutNeighborhood
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.FiniteCut
open scoped MatrixGroups

/-- The planar sides of the marked chambers are the original two-cusp
pants, with the same labels from the actual cut orbit. -/
theorem moving_original_marked_pants_planar_sides
    (T : MulticurveTopology.{u,v,w,uT} G H) (hg : 1≤g) {k : ℕ}
    (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (leaf : Fin k → Fin (T.cut o).components) (hLeaf : ∀ i,PantsLeafData (T.cut o) i (leaf i)) :
    ∀ i, ∃ U : Finset (Fin n), H.planarSide (κ i)=some U ∧ U.card=2 := by
  intro j
  let L := pantsCutLabels (T.cut o) leaf hLeaf
  let I := pantsCutStarIso (T.cut o) leaf hLeaf (T.cut_connected o) j g (T.cut_euler o)
  let P := (⟨o,L,⟨I⟩⟩ : PantsStarOrbit T g n k)
  exact pantsOrbit_curve_planar T hg P X κ hκ j

/-- At the exact count-sized threshold in the original geometry, the
actual marked tuple enumerates all physical pants in the literal model. -/
theorem moving_marked_tuple_enumerates_all_model_pants
    (T : MulticurveTopology.{u,v,w,uT} G H) (hg : 1≤g) {k : ℕ}
    (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (leaf : Fin k → Fin (T.cut o).components) (hLeaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (t : ℝ) (ht : 0<t) (htq : t<1/4) (hSize : k=pantsEnergyCount H X t)
    (hCut : ∀ i,modelEnergy (H.length (κ i))≤t) :
    ∀ γ : ModelPants H X t, ∃ i,κ i=γ.val := by
  let : Finite (ModelPants H X t) := pantsEnergyCount_finite H X t ht htq
  let : Fintype (ModelPants H X t) := Fintype.ofFinite _
  have hPlanar := moving_original_marked_pants_planar_sides X T hg o κ hκ leaf hLeaf
  let f (i : Fin k) : ModelPants H X t := ⟨κ i,hCut i,hPlanar i⟩
  have hInj : Function.Injective f := fun _ _ he => T.orbit_injective o X κ hκ (congrArg Subtype.val he)
  have hCard : Fintype.card (Fin k) = Fintype.card (ModelPants H X t) := by
    rw [Fintype.card_fin,←Nat.card_eq_fintype_card]
    exact hSize
  have hS := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hInj,hCard⟩).2
  intro γ
  obtain ⟨i,hi⟩ := hS γ
  exact ⟨i,congrArg Subtype.val hi⟩

/-- The same original marked chambers give the full simultaneous native
matching step. The actual bins and (K.19) equalities determine the physical
model bins. Every cutoff is on its own original chamber and all these
chambers remain disjoint. -/
theorem actual_WP_K17_marked_family_of_good_spectral_bins
    (D : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u,v,w} G) (N : NativeBorderedFamilySource D M)
    (FF : ActualFunnelFamily) (hs03 : WP.Stable 0 3)
    (T : MulticurveTopology.{u,v,w,uT} G H) (AC : AmbientCurveCompatibility A T)
    (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (hG : SourceGraphCertificates W) (Q : SpectralClassicalRegularity W hG)
    (hs : WP.Stable g n) (hg : 1≤g) (hc : 0<cuspScale g n)
    (hNC : ¬IsCompact (univ : Set (ActualPDE.Surface (sourceLift W g n hs X).group)))
    (hDeck : DeckRegularity (A.model g n X).surface)
    {k d : ℕ} (o : T.Orbit g n k) (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (leaf : Fin k → Fin (T.cut o).components) (hLeaf : ∀ i,PantsLeafData (T.cut o) i (leaf i))
    (a : ℝ) (ha : 0<a) (ht : 0<1/4-a*(cuspScale g n)^2)
    (b : Fin (d+1) → ℝ) (hB : Monotone b) (ρ η : ℝ) (hρ : 0<ρ)
    (hStart : ∀ j,a ≤ b j-ρ) (hWidth : ∀ i : Fin d,b i.succ-b i.castSucc ≤ η)
    (hNonneg : ∀ j,0 ≤ 1/4-b j*(cuspScale g n)^2)
    (ib : Fin k → Fin d)
    (hBand : ∀ i, (1/4-modelEnergy (H.length (κ i)))/(cuspScale g n)^2 ∈
      Ico (b (ib i).castSucc) (b (ib i).succ))
    (hMatch : ∀ (j : Fin (d+1)) (t : ℝ), (t=b j ∨ t=b j-ρ ∨ t=b j+ρ) →
      movingSourcePrefixCount hG Q g n t X = pantsEnergyCount H X (1/4-t*(cuspScale g n)^2))
    (hGood : ¬movingEdgeBinMarginBad b ρ (movingSourceDeficitPoint hG Q g n X)) :
    let l := sourceLift W g n hs X
    let Γ := l.group
    letI : DiscreteTopology Γ := sourceLift_discrete W g n hs X
    letI : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
    let B₀ := A.model g n X
    let F := cutClasses B₀.surface (AC.complete_domain g n X) B₀.curves l (physicalCut A X κ)
    let c := cuspScale g n
    let q := (4 * Real.sqrt 40 * uniformFunnelCutoffConstant) *
      Real.exp (-Real.sqrt a * (2 + Real.sqrt (c * Real.log g)))
    let m := Real.sqrt (1-Real.exp (-4*Real.sqrt a))
    ∃ (z : Fin k → ℍ) (_hz : ∀ i,z i ∈ cutOpen Γ F),
      (∀ i, sourceImage B₀ (AC.complete_domain g n X) l F (z i) =
        ((Cuts.cut o X κ hκ).piece (leaf i)).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece (leaf i)).model) ∧
      (Function.Injective (jointNeighborhoodProjection Γ (fun _ => F) z (fun _ => edgeGoodRadius g c)) →
        2*(q/(ρ*m)) < 1 →
        let V (i : Fin k) := ambientMap Γ F (z i) '' coreNeighborhood Γ F (z i) (edgeGoodRadius g c)
        Pairwise (fun i j => Disjoint (V i) (V j)) ∧ Function.Injective ib ∧
        ∀ i, ∃ (U : Set (OrbitSurface Γ)) (p φ : ActualOperator.H Γ) (e : ActualOperator.LowEnergy),
          MeasurableSet U ∧ U ⊆ V i ∧ OrbitSurface.area Γ U ≤ ENNReal.ofReal (2*Real.pi) +
            ENNReal.ofReal (H.length (κ i)*Real.sinh (edgeRadius g c+edgeTransition c)) ∧
          (∀ᵐ y ∂OrbitSurface.area Γ, y ∉ U → p y=0) ∧
          p ∈ (ActualOperator.laplacian Γ (hG g n hs X)).domain ∧ ‖p‖ = 1 ∧
          e.val ∈ Ioc (1/4-b (ib i).succ*c^2) (1/4-b (ib i).castSucc*c^2) ∧
          0 < e.val ∧ |e.val-modelEnergy (H.length (κ i))| ≤ η*c^2 ∧
          φ ∈ eigenspace (ActualOperator.laplacian Γ (hG g n hs X)) e.val ∧ ‖φ‖ = 1 ∧
          Module.finrank ℂ (eigenspace (ActualOperator.laplacian Γ (hG g n hs X)) e.val) = 1 ∧
          ‖p-φ‖ ≤ 4*(q/(ρ*m)) ∧
          OrbitSurface.area Γ (V i) ≤ ENNReal.ofReal (2*Real.pi) +
            ENNReal.ofReal (H.length (κ i)*Real.sinh (edgeGoodRadius g c)) ∧
          NormalizedTransplantedK17GroundState Γ (V i) g c
            (modelEnergy (H.length (κ i))) (H.length (κ i)) p) := by
  dsimp only
  let l := sourceLift W g n hs X
  let Γ := l.group
  let : DiscreteTopology Γ := sourceLift_discrete W g n hs X
  let : IsCancelSMul Γ ℍ := sourceLift_free W g n hs X
  let B₀ := A.model g n X
  let c := cuspScale g n
  let F := cutClasses B₀.surface (AC.complete_domain g n X) B₀.curves l (physicalCut A X κ)
  let : IsFiniteMeasure (ActualPDE.surfaceArea Γ) :=
    ⟨lt_top_iff_ne_top.mpr (source_lift_finite_area B₀.surface (AC.complete_domain g n X) l)⟩
  have hPlanar := moving_original_marked_pants_planar_sides X T hg o κ hκ leaf hLeaf
  have hBase (j : Fin (d+1)) : a ≤ b j := (hStart j).trans (sub_le_self _ hρ.le)
  have hDef (i : Fin k) : a*c^2 ≤ 1/4-modelEnergy (H.length (κ i)) :=
    (le_div_iff₀ (sq_pos_of_pos hc)).mp ((hBase (ib i).castSucc).trans (hBand i).1)
  obtain ⟨z,hz,hImage,hTrials⟩ := source_original_pants_leaf_joint_trials D M N FF hs03 T AC Cuts
    g n k o X κ hκ hDeck l g leaf hLeaf c a hc ha hDef
  refine ⟨z,hz,hImage,?_⟩
  intro hInj hSmall
  have hGood' : ¬ movingEdgeBinMarginBad b ρ (movingPhysicalModelPrefixPoint H X a c ha hc ht) :=
    fun h => hGood ((moving_physical_good_bins_iff_actual_of_matching_endpoints X hG Q hs hc a ha ht
      b ρ hρ.le hB hStart hMatch).mp h)
  have hIb : Function.Injective ib := by
    intro i j hij
    by_contra hne
    apply hGood'
    left
    refine ⟨ib i,?_⟩
    let S : Set EdgeDeficit := {x | b (ib i).castSucc ≤ x.val ∧ x.val < b (ib i).succ}
    let γ : ModelPants H X (1/4-a*c^2) := ⟨κ i,by linarith only [hDef i],hPlanar i⟩
    let δ : ModelPants H X (1/4-a*c^2) := ⟨κ j,by linarith only [hDef j],hPlanar j⟩
    have hNe : γ≠δ := fun h => hne (T.orbit_injective o X κ hκ (congrArg Subtype.val h))
    have hδ : originalPantsDeficit H X c hc _ (modelEnergyCutoff_lt a c ha hc) δ ∈ S := by
      change (1/4-modelEnergy (H.length (κ j)))/(cuspScale g n)^2 ∈
        Ico (b (ib i).castSucc) (b (ib i).succ)
      simpa only [←hij] using hBand j
    exact movingPhysicalModelPrefixPoint_two_le_bin_of_distinct H X a c ha hc ht S γ δ hNe (hBand i) hδ
  refine ⟨((joint_projection_injective_iff Γ (fun _ => F) z _).mp hInj).2,hIb,?_⟩
  intro i
  let j := ib i
  let V := ambientMap Γ F (z i) '' coreNeighborhood Γ F (z i) (edgeGoodRadius g c)
  exact actual_K17_original_pants_bin_eigenfunction X hG Q hs hc a ha ht b j ρ η hρ
    (hBase j.castSucc) (hWidth j) (hNonneg j.succ) hGood' (κ i) (hPlanar i) (hBand i)
    (hMatch j.castSucc _ (Or.inl rfl)) (hMatch j.succ _ (Or.inl rfl)) hNC V (H.length (κ i)) (hTrials hInj i) hSmall

/-- The bound in the literal native bin projection tends uniformly to zero
for fixed lower deficit and fixed positive margin under (16.3). -/
theorem moving_original_K17_bin_error_tendsto_zero (n : ℕ → ℕ)
    (hlog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (a ρ : ℝ) (ha : 0 < a) :
    Tendsto (fun g =>
      ((4 * Real.sqrt 40 * uniformFunnelCutoffConstant) *
        Real.exp (-Real.sqrt a * (2 + Real.sqrt (cuspScale g (n g)*Real.log g)))) /
        (ρ * Real.sqrt (1-Real.exp (-4*Real.sqrt a)))) atTop (𝓝 0) := by
  have hs := Real.tendsto_sqrt_atTop.comp hlog
  have ht : Tendsto (fun g => 2 + Real.sqrt (cuspScale g (n g)*Real.log g)) atTop atTop :=
    tendsto_atTop_add_const_left atTop (2:ℝ) hs
  have hExp := Real.tendsto_exp_atBot.comp
    (ht.const_mul_atTop_of_neg (neg_neg_of_pos (Real.sqrt_pos.mpr ha)))
  simpa only [Function.comp_def,mul_zero,zero_div] using
    (hExp.const_mul (4 * Real.sqrt 40 * uniformFunnelCutoffConstant)).div_const
      (ρ*Real.sqrt (1-Real.exp (-4*Real.sqrt a)))

private theorem moving_original_K17_width_area_subpower (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (g : ℕ) in atTop, ∀ w : ℝ,w ≤ Real.log g → ∀ t : ℝ,t ∈ Icc 0 1 →
      2*Real.pi+w*Real.sinh (edgeRadius g (cuspScale g (n g))+
        edgeTransition (cuspScale g (n g))+t) ≤ (g:ℝ)^ε := by
  let δ := ε/4
  let C := 2*Real.pi+δ⁻¹
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hRad := (edge_radius_numerical_proved n hc hlog).1.eventually_lt_const hδ
  have hConst : ∀ᶠ g : ℕ in atTop, C ≤ (g:ℝ)^(ε/2) := by
    have hL : Tendsto (fun g : ℕ => Real.log (g:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hExp := Real.tendsto_exp_atTop.comp (hL.const_mul_atTop (by positivity : 0<ε/2))
    filter_upwards [hExp.eventually_ge_atTop C,eventually_gt_atTop (0:ℕ)] with g hC hg
    rw [Real.rpow_def_of_pos (by exact_mod_cast hg : 0<(g:ℝ)),mul_comm]
    exact hC
  filter_upwards [hRad,hConst,hlog.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2:ℕ)] with g hg hCG hCL hG
  intro w hw t ht
  have hg₁ : (1:ℝ)<g := by exact_mod_cast (show 1<g by omega)
  have hg₀ : (0:ℝ)<g := zero_lt_one.trans hg₁
  have hL : 0<Real.log (g:ℝ) := Real.log_pos hg₁
  let c := cuspScale g (n g)
  let L := Real.log (g:ℝ)
  let r := edgeRadius g c+edgeTransition c+t
  have hC₀ : 0<c := by
    by_contra! h
    exact (not_le_of_gt zero_lt_one) (hCL.trans (mul_nonpos_of_nonpos_of_nonneg h hL.le))
  have hr₀ : 0≤r := add_nonneg
    (add_nonneg (div_nonneg (by positivity) hC₀.le) (inv_nonneg.mpr hC₀.le)) ht.1
  change (edgeRadius g c+edgeTransition c+1)/L<δ at hg
  have hr : r≤δ*L := by
    dsimp only [r]
    linarith only [(div_lt_iff₀ hL).mp hg,ht.2]
  have hsinh : Real.sinh r ≤ Real.exp (δ*L) := by
    apply le_trans _ (Real.exp_le_exp.mpr hr)
    rw [Real.sinh_eq]
    linarith only [Real.exp_pos r,Real.exp_pos (-r)]
  have hOne : 1≤Real.exp (δ*L) := Real.one_le_exp (mul_nonneg hδ.le hL.le)
  have hLexp : L≤δ⁻¹*Real.exp (δ*L) := by
    have h := Real.add_one_le_exp (δ*L)
    have hh := mul_le_mul_of_nonneg_left (show δ*L≤Real.exp (δ*L) by linarith only [h]) (inv_nonneg.mpr hδ.le)
    rwa [←mul_assoc,inv_mul_cancel₀ hδ.ne',one_mul] at hh
  change 2*Real.pi+w*Real.sinh r ≤ _
  calc
    _ ≤ 2*Real.pi+L*Real.sinh r := add_le_add_right (mul_le_mul_of_nonneg_right hw (Real.sinh_nonneg_iff.mpr hr₀)) _
    _ ≤ C*Real.exp (2*δ*L) := by
      have he : Real.exp (2*δ*L) = (Real.exp (δ*L))^2 := by
        rw [pow_two,←Real.exp_add]
        ring_nf
      rw [he]
      have h₁ : (2*Real.pi) ≤ (2*Real.pi)*(Real.exp (δ*L))^2 :=
        le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOne)
      have h₂ : L*Real.sinh r ≤ δ⁻¹*(Real.exp (δ*L))^2 := by
        calc
          _ ≤ L*Real.exp (δ*L) := mul_le_mul_of_nonneg_left hsinh hL.le
          _ ≤ _ := by rw [pow_two,←mul_assoc]; exact mul_le_mul_of_nonneg_right hLexp (Real.exp_pos _).le
      dsimp only [C]
      rw [add_mul]
      exact add_le_add h₁ h₂
    _ = C*(g:ℝ)^(ε/2) := by
      rw [Real.rpow_def_of_pos hg₀]
      congr 2
      dsimp only [δ,L]
      ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hCG (Real.rpow_nonneg hg₀.le _)).trans_eq ?_
      rw [←Real.rpow_add hg₀,show ε/2+ε/2=ε by ring]

/-- The retained cutoff support is uniformly of deterministic subpower
area for every original waist within the logarithmic cap. -/
theorem moving_original_K17_support_area_subpower (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (g : ℕ) in atTop, ∀ w : ℝ,w ≤ Real.log g →
      2*Real.pi+w*Real.sinh (edgeRadius g (cuspScale g (n g))+edgeTransition (cuspScale g (n g))) ≤ (g:ℝ)^ε :=
  (moving_original_K17_width_area_subpower n hc hlog ε hε).mono fun _ h w hw => by
    simpa only [add_zero] using h w hw 0 ⟨le_rfl,zero_le_one⟩

/-- The full open embedded neighborhoods of radius `R+ℓ+1` obey one
deterministic subpower bound at the same actual waists. -/
theorem moving_original_K17_neighborhood_area_subpower (n : ℕ → ℕ)
    (hc : Tendsto (fun g => cuspScale g (n g)) atTop (𝓝 0))
    (hlog : Tendsto (fun g => cuspScale g (n g)*Real.log g) atTop atTop)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ (g : ℕ) in atTop, ∀ w : ℝ,w ≤ Real.log g →
      2*Real.pi+w*Real.sinh (edgeGoodRadius g (cuspScale g (n g))) ≤ (g:ℝ)^ε :=
  (moving_original_K17_width_area_subpower n hc hlog ε hε).mono fun _ h w hw =>
    h w hw 1 ⟨zero_le_one,le_rfl⟩

end WP.V5.Stage1.LiteralCutTransplant
