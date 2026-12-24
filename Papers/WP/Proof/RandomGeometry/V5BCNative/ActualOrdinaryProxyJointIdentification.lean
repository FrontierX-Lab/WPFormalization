import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteCuspProxyReroot
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyChainAlmostSure
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginProxyRerootSaturation

/-! The paper's actual finite WP contribution to BC Proposition 43.
A common ordinary unidentified proxy limit is the chain metric once
the classical Brownian minimum-root identity is supplied. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2250000
open Set Filter MeasureTheory ProbabilityTheory
open scoped Topology unitInterval

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry WPQStarClassCoupling FiniteWPAreaLaw
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Brownian.TangentCoding WP.External WP.External.HyperbolicPacking

universe u v w
variable {P₀ : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P₀}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {B : SourceBundle A hc} {F : ClassicalFiniteGeometrySource}

private theorem actual_finite_proxy_nonnegative
    (n : ℕ) (t : StrictFiniteTree 0) (s u : I) :
    0 ≤ actualFiniteContourProxyDistance F n t s u := by
  let _ : DiscreteTopology (finiteStrictLift F t).group :=
    WP.V5.Stage1.CoherentLift.classicalLift_discrete _ (finiteCofiniteGroup F t).val.property.2
  unfold actualFiniteContourProxyDistance
  refine Real.sInf_nonneg ?_
  rintro _ ⟨_,_,_,_,rfl⟩
  exact dist_nonneg

private theorem strict_finite_size_ae (n : ℕ) (hn : 0 < n) :
    ∀ᵐ t ∂strictFiniteBCTreeLaw n, t.val.1.numLeaves = n := by
  have h : ∀ᵐ t ∂(strictFiniteBCTreeLaw n).map Subtype.val, t.1.numLeaves = n := by
    rw [strictFiniteBCTreeLaw_map_val n hn,←CriticalNormalization.actual_fixedSize_is_critical_conditioning 0
      ⟨le_rfl,Real.pi_pos⟩ n hn]
    unfold ProbabilityTheory.cond
    exact Measure.ae_smul_measure (ae_restrict_mem (CoefficientRoot.measurableSet_nonrootSize n)) _
  exact ae_of_ae_map measurable_subtype_coe.aemeasurable h

/-- The genuine ordinary joint limit of the finite physical proxy is
the common chain kernel. This finishes the finite WP identification in
BC Proposition 43. The classical lifetime profile and normalized
Brownian minimum-pointed distance law remain their explicit inputs. -/
theorem ae_actual_ordinary_proxy_eq_chain_of_joint_limit
    (U : ClassicalWPSource B) (hRelabel : WP.V5.CuspOpening.ClassicalWPPhysicalCuspRelabeling U)
    {Ω : Type*} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (size : ℕ → ℕ) (hSizes : Tendsto size atTop atTop) (hs : ∀ n, WP.Stable 0 (size n+2))
    (dict : ∀ n, ClassicalFiniteWPDictionary B (size n) (hs n) (U.typeData 0 (size n+2) (hs n)) F)
    (tree : ℕ → Ω → StrictFiniteTree 0) (hTree : ∀ n, Measurable (tree n))
    (hLaw : ∀ n, Q.map (tree n) = strictFiniteBCTreeLaw (size n))
    (E Z : Ω → C(ℝ,ℝ)) (D : Ω → C(I×I,ℝ))
    (hE : Measurable E) (hZ : Measurable Z)
    (hD : Measurable (fun x : Ω×(I×I) => D x.1 x.2))
    (hProfile : ∀ᵐ w ∂Q, E w 0 = 0 ∧ E w 1 = 0 ∧
      (∀ x ∈ Ioo (0:I) 1, 0 < E w x) ∧
      (∀ a b : I, a ∈ Ioo (0:I) 1 → b ∈ Ioo (0:I) 1 →
        a ≠ b → IsLocalMin (fun u : I => E w u) a → IsLocalMin (fun u : I => E w u) b →
        E w a ≠ E w b))
    (hHeight : ∀ᵐ w ∂Q,
      Tendsto (fun n => finiteNormalizedContourHeight (tree n w).val) atTop
        (𝓝 ((E w).comp ⟨Subtype.val,continuous_subtype_val⟩)))
    (hLabels : ∀ᵐ w ∂Q, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ))*actualOrdinaryContourLabelValue (tree n w) s-Z w s| < ε)
    (hProxy : ∀ᵐ w ∂Q, ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s t : I,
      |((size n:ℝ)+1)^(-(1/4:ℝ)) *
        actualFiniteContourProxyDistance F (size n) (tree n w) s t-D w (s,t)| < ε)
    (hSphereReroot : IdentDistrib
      (fun x : Ω×(I×I) => originalOrdinaryChainKernel (E x.1) (Z x.1) x.2)
      (fun x : Ω×(I×I) => originalOrdinaryChainKernel (E x.1) (Z x.1)
        (originalContourLabelFirstMinimum (Z x.1),x.2.1)) (Q.prod volume) (Q.prod volume)) :
    ∀ᵐ w ∂Q, D w = originalOrdinaryChainKernel (E w) (Z w) := by
  let C (w : Ω) : C(I,ℝ) := (E w).comp ⟨Subtype.val,continuous_subtype_val⟩
  let m (w : Ω) := originalContourLabelFirstMinimum (Z w)
  let K (w : Ω) := originalOrdinaryChainKernel (E w) (Z w)
  have hB : Measurable (fun x : Ω×(I×I) => K x.1 x.2) := by
    let read (x : Ω×(I×I)) := ((E x.1,Z x.1),x.2)
    let eval (x : (C(ℝ,ℝ)×C(ℝ,ℝ))×(I×I)) :=
      originalOrdinaryChainKernel x.1.1 x.1.2 x.2
    have hRead : Measurable read := ((hE.prodMk hZ).comp measurable_fst).prodMk measurable_snd
    have hEval : Measurable eval := measurable_originalOrdinaryChainKernel_eval
    change Measurable (eval ∘ read)
    exact hEval.comp hRead
  have hM : Measurable m := measurable_originalContourLabelFirstMinimum.comp hZ
  have hSizePos (n : ℕ) : 0 < size n := by
    have h := hs n
    unfold WP.Stable at h
    omega
  have hSizeAE : ∀ᵐ w ∂Q, ∀ n, (tree n w).val.1.numLeaves = size n := by
    apply ae_all_iff.mpr
    intro n
    have h := strict_finite_size_ae (size n) (hSizePos n)
    rw [←hLaw n] at h
    exact ae_of_ae_map (hTree n).aemeasurable h
  have hNon : ∀ᵐ w ∂Q, ∀ s t : I, 0 ≤ D w (s,t) := by
    filter_upwards [hProxy] with w hP
    intro s t
    by_contra! hneg
    obtain ⟨n,hn⟩ := (hP (-D w (s,t)) (neg_pos.mpr hneg)).exists
    have h := (abs_lt.mp (hn s t)).2
    have hn₀ := mul_nonneg (by positivity : 0 ≤ ((size n:ℝ)+1)^(-(1/4:ℝ)))
      (actual_finite_proxy_nonnegative (F:=F) (size n) (tree n w) s t)
    linarith only [h,hn₀]
  have hCompare := ae_original_ordinary_proxy_chain_comparison_of_joint_limit Q size hSizes F
    tree hTree (fun n _ => hLaw n) E Z D hProfile hHeight hLabels hProxy
  have hDom : ∀ᵐ w ∂Q, ∀ s t : I, D w (s,t) ≤ K w (s,t) := by
    filter_upwards [hCompare] with w hw
    intro s t
    change D w (s,t) ≤ originalOrdinaryChainKernel (E w) (Z w) (s,t)
    rw [originalOrdinaryChainKernel_apply]
    exact hw.1 s t
  have hRoots : ∀ᵐ w ∂Q, ∀ s : I, D w (m w,s) = (Z w s-Z w (m w))/2 ∧
      K w (m w,s) = (Z w s-Z w (m w))/2 := by
    filter_upwards [hCompare] with w hw
    intro s
    change _ ∧ originalOrdinaryChainKernel (E w) (Z w) (m w,s) = _
    rw [originalOrdinaryChainKernel_apply]
    exact hw.2 (m w) (fun u hu => originalContourLabelFirstMinimum_min (Z w) u hu) s
  obtain ⟨k,hk,hGood⟩ := exists_subseq_ae_original_finite_contour_path_good Q size hSizes
    tree hTree (fun n _ => hLaw n)
  have hkTop : Tendsto k atTop atTop := hk.tendsto_atTop
  have hProxyReroot := actual_cusp_proxy_reroot_of_joint_limit U hRelabel Q
    (size ∘ k) (hSizes.comp hkTop) (fun n => hs (k n)) (fun n => dict (k n))
    (tree ∘ k) (fun n => hTree (k n)) (fun n => hLaw (k n)) C Z D hZ hD
    (by
      filter_upwards [hSizeAE,hGood,hHeight,hLabels,hProxy] with w hN hG hC hL hP
      exact ⟨fun n => hN (k n),hG,hC.comp hkTop,
        fun ε hε => hkTop.eventually (hL ε hε),
        fun ε hε => hkTop.eventually (hP ε hε)⟩)
    (hRoots.mono fun w h s => (h s).1)
  exact ae_original_ordinary_proxy_eq_chain_of_reroot_laws Q D K m hM hD hB hNon hDom
    (hRoots.mono fun w h s => (h s).1.trans (h s).2.symm)
    hProxyReroot hSphereReroot

end WP.V5.Brownian.BC
