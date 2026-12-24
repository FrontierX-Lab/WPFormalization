import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedExteriorLimit
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedNonleadingIntegral

/-! The original leading signed exterior integral on the full physical length measure. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators _root_.Topology

namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.External.HyperbolicPacking WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.PositivePairSource
open WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairTypedOuter WP.V5.Stage1.PairSigned
open WP.V5.Stage1.PairSignedKernel WP.V5.Stage1.RootedGenus WP.V5.Spectral
open WP.V5.ActualSignedFibre WP.V5.ActualCutFibres
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.SkeletonSeries WP.Task2.CoefficientsWindows
open WP.V5.Local.SphereFamily WP.V5.Stage1.PairKernelLimit WP.V5.RootRegularity


variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
      (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
      (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))


open WP.V5.Stage1.RootedProfile WP.V5.Stage1.RootedNonleading WP.V5.Stage1.ProfileNonleading
open WP.V5.Stage1.PairTypedEdges

omit hF in
private theorem printed_exterior_leading_complement {n k1 k2 : ℕ}
    (g : ℕ) (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (x : PositiveLengths (Fintype.card p.Edge)) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let K := fun t : ExteriorInner n p =>
      printedSignedTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x
    (∑' t : ExteriorInner n p, if OriginalLeading T U h t.1 then K t else 0) =
      (∑' t : ExteriorInner n p, K t) -
      (∑' t : ExteriorInner n p,
        @ite ℝ (outsideGenus U t.1 ∈ nonleadingExteriorGenus T U h g)
          (Classical.propDecidable _) (K t) 0) := by
  intro T U K
  let V := completeGenusFamily (Fintype.card p.Edge) U h g
  have hActive (t : ExteriorInner n p) (ht : K t ≠ 0) : t.1 ∈ V := by
    have hg : ExteriorTypes p t.1 t.2.val (h ∘ selectedRoots p) (d ∘ selectedRoots p) ∧
        (∀ v, WP.Stable (t.1 v) (T.degree v + t.2.val v)) ∧ T.Connected ∧
        (∑ v, t.1 v) + Fintype.card p.Edge + 1 = g + (Fintype.card (Vertex p)+1) := by
      by_contra hn
      apply ht
      simp only [K, printedSignedTerm, T] at hn ⊢
      rw [ite_eq_right hn,zero_mul,mul_zero]
    apply (completeGenusFamily_exact T hConn U h g t.1).mpr
    refine ⟨?_,hg.2.2.2⟩
    intro a ha
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (hg.1 0).1
    · exact (hg.1 1).1
  have hComplement (a) (ha : a ∈ V) :
      outsideGenus U a ∈ nonleadingExteriorGenus T U h g ↔ ¬ OriginalLeading T U h a := by
    constructor
    · intro hA
      obtain ⟨b,hb,hba⟩ := Finset.mem_image.mp hA
      obtain ⟨hb,hb'⟩ := Finset.mem_filter.mp hb
      have hra := ((completeGenusFamily_exact T hConn U h g a).mp ha).1
      have hrb := ((completeGenusFamily_exact T hConn U h g b).mp hb).1
      have he : b = a := by
        rw [← assemble_recover U h b hrb,← assemble_recover U h a hra]
        exact congrArg (assemble U h) hba
      rwa [he] at hb'
    · intro hA
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha,hA⟩)
  let s : Finset (ExteriorInner n p) := V.sigma (fun _ => Finset.univ)
  have hZero (t : ExteriorInner n p) (ht : t ∉ s) : K t = 0 := by
    by_contra hne
    exact ht (Finset.mem_sigma.mpr ⟨hActive t hne,Finset.mem_univ _⟩)
  rw [tsum_eq_sum (s := s) (fun t ht => by simp only [hZero t ht, ite_self]),
    tsum_eq_sum (s := s) hZero,
    tsum_eq_sum (s := s) (fun t ht => by simp only [hZero t ht, ite_self]),
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  have ht' : t.1 ∈ V := (Finset.mem_sigma.mp ht).1
  by_cases hLead : OriginalLeading T U h t.1
  · have hh : ¬ outsideGenus U t.1 ∈ nonleadingExteriorGenus T U h g :=
      fun he => ((hComplement t.1 ht').mp he) hLead
    simp only [ite_eq_left hLead,ite_eq_right hh,sub_zero]
  · have hh := (hComplement t.1 ht').mpr hLead
    simp only [ite_eq_right hLead,ite_eq_left hh,sub_self]

include hF in
/-- The literal original leading exterior allocations have the full dense
limit on the same physical length measure. The exact complete nonleading
part is removed before taking the limit. -/
theorem actual_printed_signed_leading_exterior_dense_integral
    (cutTopology : MulticurveTopology.{u,v,w,z} G H) {k1 k2 : ℕ}
    (p : SlotPattern (k1+k2)) (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
    (st0 : WP.Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : WP.Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let T := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    let L0 := fun y : PositiveLengths (Fintype.card p.Edge) =>
      firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm y)
    let L1 := fun y : PositiveLengths (Fintype.card p.Edge) =>
      secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm y)
    let t0 := fun y => sourceWPIntegral F (h (selectedRoots p 0)) (d (selectedRoots p 0)) k1 st0
      (L0 y).val (L0 y).property R hR j hj f /
        wpVolume G (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1)
          (carrierBoundaryLengths (d (selectedRoots p 0)) (L0 y).val)
    let t1 := fun y => sourceWPIntegral F (h (selectedRoots p 1)) (d (selectedRoots p 1)) k2 st1
      (L1 y).val (L1 y).property S hS k hk q /
        wpVolume G (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2)
          (carrierBoundaryLengths (d (selectedRoots p 1)) (L1 y).val)
    let weight := fun y => ((∏ e,y.val e) / ((k1.factorial : ℝ)*(k2.factorial : ℝ))) *
      (t0 y * t1 y)
    let K := fun i (y : PositiveLengths (Fintype.card p.Edge)) =>
      (∑' t : ExteriorInner (ns i) p,
        if OriginalLeading T U h t.1 then
          printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
            R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y
        else 0) / (ns i : ℝ)^2
    (∀ᶠ i in atTop, Integrable (K i) positiveLengthMeasure) ∧
    Tendsto (fun i => ∫ y, K i y ∂positiveLengthMeasure)
      atTop (𝓝 (∫ y, weight y * criticalModel P G T U h d y.val ∂positiveLengthMeasure)) := by
  intro T U L0 L1 t0 t1 weight K
  let All := fun i (y : PositiveLengths (Fintype.card p.Edge)) =>
    (∑' t : ExteriorInner (ns i) p,
      printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y) / (ns i : ℝ)^2
  let Other := fun i (y : PositiveLengths (Fintype.card p.Edge)) =>
    (∑' t : ExteriorInner (ns i) p,
      @ite ℝ (outsideGenus U t.1 ∈ nonleadingExteriorGenus T U h (gs i))
        (Classical.propDecidable _)
        (printedSignedTerm F (gs i) (ns i) k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
          R S hR hS j k hj hk f q (.inl ⟨p,t⟩) y) 0) / (ns i : ℝ)^2
  have hK (i : ℕ) : K i = fun y => All i y - Other i y := by
    funext y
    dsimp only [K, All, Other]
    rw [printed_exterior_leading_complement F (gs i) p hConn h d R S hR hS j k hj hk f q y,
      sub_div]
  have hAll := actual_printed_signed_exterior_full_integral W0 S0 F hF cutTopology
    p hConn h d st0 st1 gs ns hg hd R S hR hS j k hj hk f q
  have hOther := actual_printed_signed_nonleading_exterior_dense_integral W0 S0 F hF cutTopology
    p hConn h d st0 st1 gs ns hg hd R S hR hS j k hj hk f q
  change (∀ᶠ i in atTop, Integrable (Other i) positiveLengthMeasure) ∧
    Tendsto (fun i => ∫ y, Other i y ∂positiveLengthMeasure) atTop (𝓝 0) at hOther
  have hIntegrable : ∀ᶠ i in atTop,
      Integrable (All i) positiveLengthMeasure ∧ Integrable (Other i) positiveLengthMeasure := by
    filter_upwards [hg.eventually_ge_atTop 3, hOther.1] with i hi hO
    have hs : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    have h11 : (gs i,ns i) ≠ (1,1) := by
      intro he
      have hh := congrArg Prod.fst he
      dsimp only at hh
      omega
    have h20 : (gs i,ns i) ≠ (2,0) := by
      intro he
      have hh := congrArg Prod.fst he
      dsimp only at hh
      omega
    exact ⟨by simpa only [ite_true] using
        (printed_signed_exterior_filtered_integrable W0 S0 F hF cutTopology
          (gs i) (ns i) k1 k2 hs h11 h20 p (h ∘ selectedRoots p) (d ∘ selectedRoots p)
          R S hR hS j k hj hk f q (fun _ => True) ((ns i : ℝ)^2)), hO⟩
  constructor
  · filter_upwards [hIntegrable] with i hi
    rw [hK]
    exact hi.1.sub hi.2
  · have hLimit : Tendsto (fun i =>
        (∫ y, All i y ∂positiveLengthMeasure) - ∫ y, Other i y ∂positiveLengthMeasure) atTop
        (𝓝 ((∫ y, weight y * criticalModel P G T U h d y.val ∂positiveLengthMeasure) - 0)) :=
      hAll.sub hOther.2
    rw [sub_zero] at hLimit
    apply hLimit.congr'
    filter_upwards [hIntegrable] with i hi
    rw [hK, integral_sub hi.1 hi.2]

end WP.V5.Stage1.PairKernelFold
