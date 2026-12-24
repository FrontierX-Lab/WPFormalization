import Papers.WP.Proof.Spectral.Huang.ActualJointAllocation.Nonleading
import Papers.WP.Proof.Combinatorics.DenseTwoCarrierEndpoint.Source
import Papers.WP.Proof.Spectral.Huang.ActualPairS2.Normal
import Papers.WP.Proof.Local.TwoCarrierHistogram.Coordinates

/-! Compact-uniform decay of the full nonleading Huang allocation at the dense endpoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set Filter MeasureTheory
open scoped BigOperators Classical ENNReal _root_.Topology

namespace WP.V5.AHJointAllocation
open WP WP.External WP.Critical WP.External.HyperbolicPacking WP.V5.Spectral WP.V5.Local
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.OrbitalVolume
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.SourceSlotRealization
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairSourceWeight WP.V5.Stage1.RootedNonleading
open WP.V5.Stage1.PairHistogram WP.V5.AHJointKernel WP.V5.DenseTwoCarrier
open WP.V5.Stage1.PositivePairSource WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.NonsimpleFunctional

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W0) (M : HuangBorderedModuliFamily.{u,v,w} G)
  (N : NativeBorderedFamilySource Slices M)

private theorem nonleading_profile_dense_uniform {k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (hConn : (twoRootSkeleton p (Equiv.refl _)).Connected)
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ)
    (st0 : Stable (h (selectedRoots p 0)) (d (selectedRoots p 0)+k1))
    (st1 : Stable (h (selectedRoots p 1)) (d (selectedRoots p 1)+k2))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (W : ℝ) (hW : 0 ≤ W) :
    let S := twoRootSkeleton p (Equiv.refl _)
    let U : Finset _ := {selectedRoots p 0,selectedRoots p 1}
    TendstoUniformlyOn (fun i x =>
      (nonleadingKernel (G := G) S U h d x (g := gs i) (n := ns i) / cuspVolume G (gs i) (ns i)) /
        (ns i:ℝ)^2) (fun _ => 0) atTop {x | ∀e, x e ∈ Icc (0:ℝ) W} := by
  intro S U
  let F := fun i (x : Fin (Fintype.card p.Edge) → ℝ) =>
    (nonleadingKernel (G := G) S U h d x (g := gs i) (n := ns i) / cuspVolume G (gs i) (ns i)) /
      (ns i:ℝ)^2
  let X : Set (Fin (Fintype.card p.Edge) → ℝ) := {x | ∀e,x e ∈ Icc 0 W}
  have hTwo : U.card = 2 := Finset.card_pair
    (fun he => (by decide : (0 : Fin 2) ≠ 1) (selectedRoots_injective p he))
  have hCover (e : Fin (Fintype.card p.Edge)) : S.edgeVertex (e,0) ∈ U ∨ S.edgeVertex (e,1) ∈ U := by
    obtain ⟨b,i,hbi⟩ := independent_two_root_edge_cover p (Equiv.refl _) e
    have hi : selectedRoots p i ∈ U := by fin_cases i <;> simp [U]
    have he : S.edgeVertex (e,b) ∈ U := hbi.symm ▸ hi
    fin_cases b
    · exact Or.inl he
    · exact Or.inr he
  have hRoot (i) (hi : i ∈ U) : Stable (h i) (S.degree i + d i) := by
    simp only [U,Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa only [S,first_degree,Nat.add_comm] using st0
    · simpa only [S,second_degree,Nat.add_comm] using st1
  change TendstoUniformlyOn F (fun _ => 0) atTop X
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hLate
  have hBad : ∃ᶠ i in atTop, ∃ x ∈ X, ε ≤ |F i x| := by
    simpa only [not_forall,not_imp,not_lt,exists_prop,Real.dist_eq,zero_sub,abs_neg]
      using not_eventually.mp hLate
  have hChoice (i : ℕ) : ∃ x ∈ X, (∃ y ∈ X, ε ≤ |F i y|) → ε ≤ |F i x| := by
    by_cases hi : ∃ y ∈ X, ε ≤ |F i y|
    · obtain ⟨y,hy,hn⟩ := hi
      exact ⟨y,hy,fun _ => hn⟩
    · exact ⟨fun _ => 0,fun _ => ⟨le_rfl,hW⟩,fun h' => (hi h').elim⟩
  choose xs hxs hx using hChoice
  have hLim : Tendsto (fun i => F i (xs i)) atTop (𝓝 0) :=
    actual_two_carrier_nonleading_dense_sequential P G S hConn U hTwo hCover h d hRoot
      gs ns hg hd W hW xs hxs
  obtain ⟨i,hi,hsmall⟩ := (hBad.and_eventually (Metric.tendsto_nhds.mp hLim ε hε)).exists
  exact (not_lt_of_ge (hx i hi)) (by simpa only [Real.dist_eq,sub_zero] using hsmall)

include W0 Slices N in
/-- Every original nonleading Huang pattern is uniformly negligible on
its exact physical length box, with the original two actual rooted averages. -/
theorem actual_nonleading_orbital_pattern_dense_bound (m : ℕ) {k1 k2 : ℕ}
    (p : SlotPattern (k1+k2))
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (f q : ℝ → ℝ) (T S B C W : ℝ) (hW : 0 ≤ W)
    (hf : HuangTest f T B) (hq : HuangTest q S C) (hfn : ∀t,0 ≤ f t) (hqn : ∀t,0 ≤ q t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ physicalBox (Fintype.card p.Edge) W,
      ENNReal.ofReal (((cuspVolume G (gs i) (ns i))⁻¹) / (ns i : ℝ)^2) *
        (∑'a : (Fin (Fintype.card (Vertex p)+1) → ℕ) × (Fin (ns i) → Fin (Fintype.card (Vertex p)+1)),
          nonleadingAdmissibleOrbitalKernel M (gs i) m p a (Equiv.refl _) x f q T S) ≤
      ENNReal.ofReal ε := by
  intro ε hε
  let I := (Fin 2 → Fin (m+3)) × (Fin 2 → Fin (m+3))
  let S2 := twoRootSkeleton p (Equiv.refl _)
  let U : Finset _ := {selectedRoots p 0,selectedRoots p 1}
  let h (t : I) (v : Fin (Fintype.card (Vertex p)+1)) :=
    if v = selectedRoots p 0 then (t.1 0).val else (t.1 1).val
  let d (t : I) (v : Fin (Fintype.card (Vertex p)+1)) :=
    if v = selectedRoots p 0 then (t.2 0).val else (t.2 1).val
  let Good (t : I) : Prop :=
    Stable (h t (selectedRoots p 0)) (d t (selectedRoots p 0)+k1) ∧
    Stable (h t (selectedRoots p 1)) (d t (selectedRoots p 1)+k2) ∧
    2*h t (selectedRoots p 0)+d t (selectedRoots p 0)+k1 ≤ m+2 ∧
    2*h t (selectedRoots p 1)+d t (selectedRoots p 1)+k2 ≤ m+2
  let L0 (x : PositiveLengths (Fintype.card p.Edge)) :=
    firstSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
  let L1 (x : PositiveLengths (Fintype.card p.Edge)) :=
    secondSourceLengths p (positiveLengthEquiv (Equiv.refl _).symm x)
  let D (i : ℕ) := ((cuspVolume G (gs i) (ns i))⁻¹) / (ns i : ℝ)^2
  let K (t : I) (i : ℕ) (x : PositiveLengths (Fintype.card p.Edge)) :=
    nonleadingKernel (G := G) S2 U (h t) (d t) x.val (g := gs i) (n := ns i)
  let V0 (t : I) (ht : Good t) (x : PositiveLengths (Fintype.card p.Edge)) :=
    huangCarrierFibre G M (h t (selectedRoots p 0)) (d t (selectedRoots p 0)) k1 ht.1
      (L0 x).val f T
  let V1 (t : I) (ht : Good t) (x : PositiveLengths (Fintype.card p.Edge)) :=
    huangCarrierFibre G M (h t (selectedRoots p 1)) (d t (selectedRoots p 1)) k2 ht.2.1
      (L1 x).val q S
  by_cases hp : S2.Connected
  · have hk := connected_root_degrees_pos p hp
    obtain ⟨K0,hK0,hSource⟩ := Classical.intrinsic_fibre_source W0 Slices M N
    let η := ε/(Fintype.card I + 1 : ℝ)
    have hη : 0 < η := div_pos hε (by positivity)
    have hEach (t : I) : ∀ᶠ i in atTop, ∀ x ∈ physicalBox (Fintype.card p.Edge) W,
        ENNReal.ofReal (D i) *
          (if ht : Good t then (ENNReal.ofReal (V0 t ht x)*ENNReal.ofReal (V1 t ht x)) *
            ENNReal.ofReal (K t i x) else 0) ≤ ENNReal.ofReal η := by
      by_cases ht : Good t
      · let A0 := K0*(carrierComplexity (h t (selectedRoots p 0))
          (d t (selectedRoots p 0)) k1:ℝ)*(1+T)*Real.exp T*B
        let A1 := K0*(carrierComplexity (h t (selectedRoots p 1))
          (d t (selectedRoots p 1)) k2:ℝ)*(1+S)*Real.exp S*C
        have hA0 : 0 ≤ A0 := by unfold A0; have := hf.1; have := hf.2.1; positivity
        have hA1 : 0 ≤ A1 := by unfold A1; have := hq.1; have := hq.2.1; positivity
        have hb0 (x : PositiveLengths (Fintype.card p.Edge)) : V0 t ht x ≤ A0 := by
          apply (le_abs_self _).trans
          exact ((hSource _ _ k1 ht.1 hk.1 f T B hf).2 (L0 x).val (L0 x).property).2.1
        have hb1 (x : PositiveLengths (Fintype.card p.Edge)) : V1 t ht x ≤ A1 := by
          apply (le_abs_self _).trans
          exact ((hSource _ _ k2 ht.2.1 hk.2 q S C hq).2 (L1 x).val (L1 x).property).2.1
        have hLim := nonleading_profile_dense_uniform (G := G) p hp (h t) (d t) ht.1 ht.2.1
          gs ns hg hd W hW
        let a := η / (A0*A1+1)
        have ha : 0 < a := div_pos hη (by positivity)
        filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLim a ha] with i hi
        intro x hx
        have hx' (e) : x.val e ∈ Icc (0:ℝ) W := ⟨(x.property e).le,hx e⟩
        have hSmall : D i * K t i x ≤ a := by
          have hh := hi x.val hx'
          rw [Real.dist_eq,zero_sub,abs_neg] at hh
          apply (le_abs_self _).trans
          convert hh.le using 1
          · dsimp only [D,K,S2,U]
            ring
        have hD : 0 ≤ D i := div_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (sq_nonneg _)
        rw [dite_eq_left ht]
        calc
          _ = (ENNReal.ofReal (V0 t ht x)*ENNReal.ofReal (V1 t ht x)) *
              ENNReal.ofReal (D i*K t i x) := by rw [ENNReal.ofReal_mul hD]; ac_rfl
          _ ≤ (ENNReal.ofReal A0 * ENNReal.ofReal A1) * ENNReal.ofReal a :=
            mul_le_mul' (mul_le_mul' (ENNReal.ofReal_le_ofReal (hb0 x))
              (ENNReal.ofReal_le_ofReal (hb1 x))) (ENNReal.ofReal_le_ofReal hSmall)
          _ ≤ ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_mul hA0, ← ENNReal.ofReal_mul (mul_nonneg hA0 hA1)]
            apply ENNReal.ofReal_le_ofReal
            have hden : 0 < A0*A1+1 := by positivity
            unfold a
            rw [← mul_div_assoc]
            exact (div_le_iff₀ hden).mpr (by nlinarith)
      · exact Eventually.of_forall (fun _ x _ => by simp only [dite_eq_right ht,mul_zero,zero_le])
    have hAll := (eventually_all_finite (I := (univ : Set I)) Set.finite_univ).mpr (fun t _ => hEach t)
    filter_upwards [hAll] with i hi
    intro x hx
    rw [all_actual_nonleading_orbital_allocations_finite_joint_kernels W0 Slices M N (gs i) m p hp
      x T S B C f q hf hq hfn hqn,Finset.mul_sum]
    apply (Finset.sum_le_sum (fun t _ => hi t (mem_univ _) x hx)).trans
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hc : (↑(Fintype.card I) : ℝ≥0∞) = ENNReal.ofReal (Fintype.card I : ℝ) := by simp
    rw [hc,← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right (by linarith : (Fintype.card I : ℝ) ≤ Fintype.card I + 1)
      hη.le).trans_eq (by dsimp [η]; field_simp)
  · exact Eventually.of_forall (fun i x _ => by
      have hz (a : (Fin (Fintype.card (Vertex p)+1) → ℕ) × (Fin (ns i) → Fin (Fintype.card (Vertex p)+1))) :
          nonleadingAdmissibleOrbitalKernel M (gs i) m p a (Equiv.refl _) x f q T S = 0 := by
        unfold nonleadingAdmissibleOrbitalKernel admissibleOrbitalKernel
        dsimp only [S2] at hp
        simp only [hp,and_false,ite_false,ite_self]
      simp only [hz,tsum_zero,mul_zero,zero_le])

end WP.V5.AHJointAllocation
