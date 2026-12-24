import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeConditionalEstimate
import Papers.WP.Proof.Critical.CutCriticalCuts
import Papers.WP.Proof.Critical.CutFixedEnds

/-! The one- and two-prescribed-old-end conditional estimates of (K.11).
Each assertion keeps the chosen original label at its actual leaf. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.Critical.CutGraphOrbits

open Finset
open scoped BigOperators Classical

private theorem fixed_ends_gamma_sum_genus_rate {Q u v w j : ℕ}
    (hj : j = 1 ∨ j = 2) (R : CutVertexPartition Q u v w)
    (k : ℕ) (p : Fin Q → ℕ) (hp : ∀ i, 1 ≤ p i) (hpsum : (∑ c, p c) = 2*k)
    (h01 : ∀ i, p (R.oneVertex i) = 1) (h02 : ∀ i, p (R.twoVertex i) = 2) (i₀ : Fin u)
    (hw : 1 ≤ w) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ n : ℕ, ((j+n:ℕ):ℝ) ≤ A*Real.sqrt g →
      ∀ (s : Finset (Fin w → ℕ)) (e : Fin j ↪ Fin (j+n)),
        (∀ b ∈ s, (∀ i, Stable (b i) (p (R.stableVertex i))) ∧
          (∑ c, R.genusVector b c)+k+1=g+Q) →
        ((∑ b ∈ s, ∑ σ : {σ : Fin (j+n) → Fin Q // ∀ i, σ (e i)=R.oneVertex i₀},
          ∏ c, Real.Gamma (complexity (R.genusVector b c) (p c+cutCuspHistogram σ.val c))) /
          Real.Gamma (complexity g (j+n))) ≤ C*(g:ℝ)^(1-(w:ℝ)-((v:ℝ)+j)/2) := by
  rcases hj with rfl | rfl
  · simpa only [complexity,Nat.cast_one] using
      R.one_fixed_end_gamma_sum_genus_rate k p hp hpsum h01 h02 i₀ hw A hA
  · have he : 1-(w:ℝ)-((v:ℝ)+(2:ℕ))/2 = -(w:ℝ)-(v:ℝ)/2 := by norm_num; ring
    simpa only [complexity,he] using R.two_fixed_ends_gamma_sum_genus_rate k p hp hpsum h01 h02 i₀ A hA

/-- The original canonical cut assignments with the selected old ends
held fixed at the same planar leaf. All other named ends are summed. -/
theorem canonical_partition_fixed_ends_gamma_rate {k Q u v w j : ℕ}
    (hj : j = 1 ∨ j = 2) (hk : 1 ≤ k) (hw : 1 ≤ w)
    (S : CutSkeleton k Q) (hS : S.Connected) (R : CutVertexPartition Q u v w)
    (h01 : ∀ i, S.degree (R.oneVertex i) = 1) (h02 : ∀ i, S.degree (R.twoVertex i) = 2)
    (i₀ : Fin u) (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      ((j+n:ℕ):ℝ) ≤ A*Real.sqrt g → ∀ e : Fin j ↪ Fin (j+n),
      (∑ a ∈ (canonicalAllocations S g (j+n)).filter
          (fun a => PartitionAdmissible S R a ∧ ∀ i, a.2 (e i) = R.oneVertex i₀),
        allocationGamma S a) / Real.Gamma (complexity g (j+n)) ≤
        C*(g:ℝ)^(1-(w:ℝ)-((v:ℝ)+j)/2) := by
  obtain ⟨C,hC,G₀,hRate⟩ := fixed_ends_gamma_sum_genus_rate hj R k S.degree
    (S.degree_pos hk hS) S.sum_degree h01 h02 i₀ hw A hA
  refine ⟨C,hC,max G₀ 2,?_⟩
  intro g hg n hn e
  let s := (canonicalAllocations S g (j+n)).filter
    (fun a => PartitionAdmissible S R a ∧ ∀ i, a.2 (e i) = R.oneVertex i₀)
  have ha01 : ∀ a ∈ s, ∀ i, (a.1 (R.oneVertex i)).val = 0 :=
    fun a ha => (mem_filter.mp ha).2.1.1
  have ha02 : ∀ a ∈ s, ∀ i, (a.1 (R.twoVertex i)).val = 0 :=
    fun a ha => (mem_filter.mp ha).2.1.2.1
  have hstable : ∀ a ∈ s, ∀ i, Stable (a.1 (R.stableVertex i)).val (S.degree (R.stableVertex i)) :=
    fun a ha => (mem_filter.mp ha).2.1.2.2
  have hs : ∀ b ∈ s.image (stableGenera R), (∀ i, Stable (b i) (S.degree (R.stableVertex i))) ∧
      (∑ c, R.genusVector b c)+k+1=g+Q := by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    refine ⟨hstable a ha,?_⟩
    rw [stableGenera_recover R a (ha01 a ha) (ha02 a ha)]
    exact ((mem_canonicalAllocations S a).mp (mem_filter.mp ha).1).1
  have hSum := sum_allocationGamma_le_stableGenera S R s ha01 ha02
    (fun _ σ => ∀ i, σ (e i)=R.oneVertex i₀)
    (fun a ha => (mem_filter.mp ha).2.2)
  have hSum' : (∑ a ∈ s, allocationGamma S a) ≤
      ∑ b ∈ s.image (stableGenera R),
        ∑ σ : {σ : Fin (j+n) → Fin Q // ∀ i, σ (e i)=R.oneVertex i₀},
          ∏ c, Real.Gamma (complexity (R.genusVector b c)
            (S.degree c+cutCuspHistogram σ.val c)) := by
    refine hSum.trans_eq ?_
    apply sum_congr rfl
    intro b _
    let G (σ : Fin (j+n) → Fin Q) :=
      ∏ c, Real.Gamma (complexity (R.genusVector b c) (S.degree c+cutCuspHistogram σ c))
    have he := sum_subtype (p := fun σ : Fin (j+n) → Fin Q => ∀ i, σ (e i)=R.oneVertex i₀)
      (F := inferInstance)
      (univ.filter (fun σ : Fin (j+n) → Fin Q => ∀ i, σ (e i)=R.oneVertex i₀))
      (fun x => by simp) G
    rw [sum_filter] at he
    convert he using 1
    apply sum_congr rfl
    intro σ _
    by_cases h : ∀ i, σ (e i)=R.oneVertex i₀ <;> simp [h,G]
  refine (div_le_div_of_nonneg_right hSum' ?_).trans (hRate g (by omega) n hn _ e hs)
  refine (Real.Gamma_pos_of_pos ?_).le
  exact_mod_cast (by unfold complexity; omega : 0 < complexity g (j+n))

end WP.Critical.CutGraphOrbits

namespace WP.V5.Critical.DisjointPants

open WP WP.External WP.Critical WP.Critical.CutGraphOrbits
open WP.V5.Stage1.MovingEdgeBoundaryCost
open Finset Set MeasureTheory
open scoped BigOperators ENNReal Classical

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The actual conditional WP sum for an ordered complement cut, with
one or two distinguished old boundary slots on the same planar leaf.
The bound is uniform in the marked lengths and the specified slots. -/
theorem moving_edge_conditional_fixed_ends_estimate
    (MI : MirzakhaniIntegration G H T) {k Q u₀ v₀ w₀ j : ℕ}
    (hj : j = 1 ∨ j = 2) (hk : 1 ≤ k) (hk₂ : k ≤ 2) (hQ : 1 ≤ Q) (hw : 1 ≤ w₀)
    (S : CutSkeleton k Q) (hS : S.Connected) (R : CutVertexPartition Q u₀ v₀ w₀)
    (h01 : ∀ i, S.degree (R.oneVertex i)=1) (h02 : ∀ i, S.degree (R.twoVertex i)=2)
    (i₀ : Fin u₀) (A : ℝ) (hA : 0 < A) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ G₀ : ℕ, ∀ g ≥ G₀, ∀ n : ℕ,
      ((j+n:ℕ):ℝ) ≤ A*Real.sqrt g →
      ∀ (hr : r ≤ j+n) (e : Fin j ↪ Fin r) (s : Fin r → ℝ) (L B : ℝ),
      0 ≤ L → 0 ≤ B → (∀ i, s i ∈ Set.Icc 0 L) →
      ∀ O : Finset (Orbits T S (g:=g) (n:=j+n)),
      (∀ o ∈ O, PartitionAdmissible S R (boundedAllocation T S o) ∧
        ∀ i, (boundedAllocation T S o).2 (Fin.castLE hr (e i)) = R.oneVertex i₀) →
      (∑ o ∈ O, conditionalComplementOrbitIntegral T o.val hr s B) ≤
        ENNReal.ofReal (C*Real.exp (r*L/2+B)*(1+B)^4*(g:ℝ)^(1-(w₀:ℝ)-((v₀:ℝ)+j)/2)) := by
  obtain ⟨C₁,hC₁,G₁,hUnit⟩ := sum_orbit_expectation_gamma_envelope G T MI k Q hk hQ A 1 hA zero_le_one
  obtain ⟨C₂,hC₂,G₂,hGamma⟩ := canonical_partition_fixed_ends_gamma_rate
    hj hk hw S hS R h01 h02 i₀ A hA
  refine ⟨16*C₁*C₂,by positivity,max 3 (max G₁ G₂),?_⟩
  intro g hg n hn hr e s L B hL hB hs O hO
  let E := Real.exp (r*L/2+B)*(1+B)^4
  let F := e.trans (Fin.castLEEmb hr)
  let J (o : Orbits T S (g:=g) (n:=j+n)) :=
    ∫⁻ X, T.orbitSum o.val (cutLengthTest k 1) X ∂wpProbability G g (j+n)
  have hCount : 1 ≤ j+n := by rcases hj with rfl | rfl <;> omega
  have hBox : (∑ o ∈ O, J o) ≤ ENNReal.ofReal (C₁*C₂*(g:ℝ)^(1-(w₀:ℝ)-((v₀:ℝ)+j)/2)) := by
    refine (hUnit g (by omega) (j+n) hCount hn S O
      (fun a => PartitionAdmissible S R a ∧ ∀ i, a.2 (F i) = R.oneVertex i₀) hO).trans
      (ENNReal.ofReal_le_ofReal ?_)
    rw [mul_div_assoc, mul_assoc]
    have hb := mul_le_mul_of_nonneg_left (hGamma g (by omega) n hn F) hC₁.le
    convert hb using 3
    apply sum_congr _ (fun _ _ => rfl)
    ext a
    simp
  have hTerm (q : Orbits T S (g:=g) (n:=j+n)) :
      conditionalComplementOrbitIntegral T q.val hr s B ≤ ENNReal.ofReal (16*E)*J q := by
    exact conditional_complement_orbit_integral_le_unit_box_mul T MI (by omega) hCount hk hk₂
      q.val hr s L B hL hB hs
  calc
    _ ≤ ∑ o ∈ O, ENNReal.ofReal (16*E)*J o := sum_le_sum (fun o _ => hTerm o)
    _ = ENNReal.ofReal (16*E)*∑ o ∈ O, J o := (mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (16*E)*ENNReal.ofReal (C₁*C₂*(g:ℝ)^(1-(w₀:ℝ)-((v₀:ℝ)+j)/2)) :=
      mul_le_mul' le_rfl hBox
    _ = _ := by rw [←ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [E]; ring

end WP.V5.Critical.DisjointPants
