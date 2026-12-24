import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCuspMarkedProxyLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCuspCeilingLaw
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! The first reroot law in BC Proposition 43 on the same coupled
ordinary contour and unidentified physical proxy limit. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.External WP.External.HyperbolicPacking

universe u v w
variable {P₀ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P₀}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {F : ClassicalFiniteGeometrySource}

/-- WP exchangeability and the actual marked proxy limits give the
first limiting reroot identity, with the minimum of the ordinary label
code on the very same joint limit. -/
theorem actual_cusp_proxy_reroot_of_joint_limit
    (U : ClassicalWPSource B) (hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U)
    {Ω : Type*} [MeasurableSpace Ω] (Q₀ : Measure Ω) [IsProbabilityMeasure Q₀]
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop) (hs : ∀ n, WP.Stable 0 (size n+2))
    (dict : ∀ n, ClassicalFiniteWPDictionary B (size n) (hs n) (U.typeData 0 (size n+2) (hs n)) F)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, Q₀.map (tree n) = strictFiniteBCTreeLaw (size n))
    (C : Ω → C(I,ℝ)) (Z : Ω → C(ℝ,ℝ)) (D : Ω → C(I×I,ℝ)) (hZ : Measurable Z)
    (hD : Measurable (fun x : Ω×(I×I) => D x.1 x.2))
    (hJoint : ∀ᵐ ω ∂Q₀, (∀ n, (tree n ω).val.1.numLeaves = size n) ∧
      (∀ᶠ n in atTop, OriginalFiniteContourPathGood (size n) (tree n ω)) ∧
      Tendsto (fun n => finiteNormalizedContourHeight (tree n ω).val) atTop (𝓝 (C ω)) ∧
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
        |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n ω) s-Z ω s| < ε) ∧
      (∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
        |((size n:ℝ)+1)^(-(1/4:ℝ))*
          actualFiniteContourProxyDistance F (size n) (tree n ω) s t-D ω (s,t)| < ε))
    (hRoot : ∀ᵐ ω ∂Q₀, ∀ s : I,
      D ω (originalContourLabelFirstMinimum (Z ω),s) =
        (Z ω s-Z ω (originalContourLabelFirstMinimum (Z ω)))/2) :
    let Q := Q₀.prod (volume : Measure (I×I))
    IdentDistrib (fun x : Ω×(I×I) => D x.1 x.2)
      (fun x : Ω×(I×I) => D x.1 (originalContourLabelFirstMinimum (Z x.1),x.2.1)) Q Q := by
  intro Q
  let m (ω : Ω) := originalContourLabelFirstMinimum (Z ω)
  let eval (x : Ω×(I×I)) := D x.1 x.2
  let rootEval (x : Ω×(I×I)) := D x.1 (m x.1,x.2.1)
  let a (n : ℕ) := ((size n:ℝ)+1)^(-(1/4:ℝ))
  let X (n : ℕ) (x : Ω×(I×I)) := a n * actualFiniteCuspRankMatrix F (size n) (tree n x.1)
    (originalFullCuspRank (size n) x.2.1) (originalFullCuspRank (size n) x.2.2)
  let Y (n : ℕ) (x : Ω×(I×I)) := a n * actualFiniteCuspRankMatrix F (size n) (tree n x.1)
    (Fin.last (size n+1)) (originalFullCuspRank (size n) x.2.1)
  have hM : Measurable m := measurable_originalContourLabelFirstMinimum.comp hZ
  have hR : Measurable rootEval := hD.comp (measurable_fst.prodMk
    ((hM.comp measurable_fst).prodMk measurable_snd.fst))
  have hX (n : ℕ) : Measurable (X n) := by
    let distAt (p : StrictFiniteTree 0×(Fin (size n+2)×Fin (size n+2))) :=
      actualFiniteCuspRankMatrix F (size n) p.1 p.2.1 p.2.2
    let data (x : Ω×(I×I)) := (tree n x.1,
      (originalFullCuspRank (size n) x.2.1,originalFullCuspRank (size n) x.2.2))
    have hDdata : Measurable data := ((hTree n).comp measurable_fst).prodMk
      (((measurable_originalFullCuspRank (size n)).comp measurable_snd.fst).prodMk
        ((measurable_originalFullCuspRank (size n)).comp measurable_snd.snd))
    have hd : Measurable distAt := measurable_actualFiniteCuspRankMatrix F (size n)
    change Measurable (fun x => a n * (distAt ∘ data) x)
    exact (hd.comp hDdata).const_mul (a n)
  have hY (n : ℕ) : Measurable (Y n) := by
    let distAt (p : StrictFiniteTree 0×(Fin (size n+2)×Fin (size n+2))) :=
      actualFiniteCuspRankMatrix F (size n) p.1 p.2.1 p.2.2
    let data (x : Ω×(I×I)) := (tree n x.1,
      (Fin.last (size n+1),originalFullCuspRank (size n) x.2.1))
    have hDdata : Measurable data := ((hTree n).comp measurable_fst).prodMk
      (measurable_const.prodMk ((measurable_originalFullCuspRank (size n)).comp measurable_snd.fst))
    have hd : Measurable distAt := measurable_actualFiniteCuspRankMatrix F (size n)
    change Measurable (fun x => a n * (distAt ∘ data) x)
    exact (hd.comp hDdata).const_mul (a n)
  have hMargs : ∀ᵐ u ∂(volume : Measure I), u ≠ (1:I) := by rw [ae_iff]; simp
  have hFst : ∀ᵐ x : Ω×(I×I) ∂Q, x.2.1 ≠ (1:I) :=
    quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_fst.ae hMargs)
  have hSnd : ∀ᵐ x : Ω×(I×I) ∂Q, x.2.2 ≠ (1:I) :=
    quasiMeasurePreserving_snd.ae (quasiMeasurePreserving_snd.ae hMargs)
  have hXA : ∀ᵐ x ∂Q, Tendsto (fun n => X n x) atTop (𝓝 (eval x)) := by
    filter_upwards [quasiMeasurePreserving_fst.ae hJoint,hFst,hSnd] with x hJ hu hv
    obtain ⟨hN,_,hC,_,hD'⟩ := hJ
    have hSize' : Tendsto (fun n => (tree n x.1).val.1.numLeaves) atTop atTop := by simpa only [hN] using hSize
    have h := actual_finite_cusp_pair_tendsto_original_proxy F (fun n => tree n x.1) hSize'
      (C x.1) hC (D x.1) (by simpa only [hN] using hD') x.2.1 x.2.2
      (lt_of_le_of_ne x.2.1.property.2 hu) (lt_of_le_of_ne x.2.2.property.2 hv)
    apply h.congr
    intro n
    exact congrArg (fun k : ℕ => ((k:ℝ)+1)^(-(1/4:ℝ)) *
      actualFiniteCuspRankMatrix F k (tree n x.1) (originalFullCuspRank k x.2.1)
        (originalFullCuspRank k x.2.2)) (hN n)
  have hYA : ∀ᵐ x ∂Q, Tendsto (fun n => Y n x) atTop (𝓝 (rootEval x)) := by
    filter_upwards [quasiMeasurePreserving_fst.ae hJoint,quasiMeasurePreserving_fst.ae hRoot,hFst]
      with x hJ hR' hu
    obtain ⟨hN,hGood,hC,hLabel,_⟩ := hJ
    have hSize' : Tendsto (fun n => (tree n x.1).val.1.numLeaves) atTop atTop := by simpa only [hN] using hSize
    have h := actual_finite_cusp_origin_tendsto_label_gap F (fun n => tree n x.1) hSize'
      (by simpa only [hN] using hGood) (C x.1) hC (Z x.1) (by simpa only [hN] using hLabel)
      x.2.1 (lt_of_le_of_ne x.2.1.property.2 hu)
    rw [show rootEval x = (Z x.1 x.2.1-Z x.1 (m x.1))/2 from hR' _]
    apply h.congr
    intro n
    exact congrArg (fun k : ℕ => ((k:ℝ)+1)^(-(1/4:ℝ)) *
      actualFiniteCuspRankMatrix F k (tree n x.1) (Fin.last (k+1))
        (originalFullCuspRank k x.2.1)) (hN n)
  have hEqMap : ∀ᶠ n in atTop, Q.map (X n) = Q.map (Y n) := by
    filter_upwards [hSize.eventually_ge_atTop 2] with n hn
    let R (x : Ω×(I×I)) := (tree n x.1,x.2)
    have hMapR : Q.map R = (strictFiniteBCTreeLaw (size n)).prod volume := by
      change (Q₀.prod (volume : Measure (I×I))).map (Prod.map (tree n) id) = _
      rw [←Measure.map_prod_map Q₀ (volume : Measure (I×I)) (hTree n) measurable_id,Measure.map_id,hLaw n]
    let f (z : StrictFiniteTree 0×(I×I)) := actualFiniteCuspRankMatrix F (size n) z.1
      (originalFullCuspRank (size n) z.2.1) (originalFullCuspRank (size n) z.2.2)
    let g (z : StrictFiniteTree 0×(I×I)) := actualFiniteCuspRankMatrix F (size n) z.1
      (Fin.last (size n+1)) (originalFullCuspRank (size n) z.2.1)
    have hmR : Measurable R := ((hTree n).comp measurable_fst).prodMk measurable_snd
    have h := (actual_finite_cusp_ceilingPair_identDistrib_origin U hRelabel (dict n) hn).comp
      (measurable_const.mul measurable_id : Measurable (fun y : ℝ => a n*y))
    change Q.map (((a n * ·) ∘ f) ∘ R) = Q.map (((a n * ·) ∘ g) ∘ R)
    rw [←AEMeasurable.map_map_of_aemeasurable (hMapR.symm ▸ h.aemeasurable_fst) hmR.aemeasurable,
      ←AEMeasurable.map_map_of_aemeasurable (hMapR.symm ▸ h.aemeasurable_snd) hmR.aemeasurable,
      hMapR]
    exact h.map_eq
  have hXD := tendstoInDistribution_of_ae_tendsto (fun n => (hX n).aemeasurable) hD.aemeasurable hXA
  have hYD := tendstoInDistribution_of_ae_tendsto (fun n => (hY n).aemeasurable) hR.aemeasurable hYA
  have hY' : TendstoInDistribution X atTop rootEval (fun _ => Q) Q := by
    refine ⟨fun n => (hX n).aemeasurable,hR.aemeasurable,?_⟩
    exact hYD.tendsto.congr' (hEqMap.mono (fun n he => Subtype.ext he.symm))
  exact ⟨hD.aemeasurable,hR.aemeasurable,tendstoInDistribution_unique X hXD hY'⟩

end WP.V5.Brownian.BC
