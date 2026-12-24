import Papers.WP.Proof.Spectral.Supercritical.WeightedStar.CountComparison

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.SupercriticalStar
open Finset Matrix
open scoped InnerProductSpace
variable {n:ℕ}

def literalRateCount (m κ:Fin n→ℝ)(u:ℝ) : ℕ :=
  (univ.filter fun i=>leafRate m κ i ≤ u).card

def starPositiveCount (m0:ℝ)(m κ:Fin n→ℝ)(u:ℝ) : ℕ :=
  (univ.filter fun i=>0 < (starMatrix_hermitian m0 m κ).eigenvalues i ∧
    (starMatrix_hermitian m0 m κ).eigenvalues i ≤ u).card

lemma diagonalRateCount_eq_literal (m κ:Fin n→ℝ)(u:ℝ) :
    diagonalRateCount m κ u=literalRateCount m κ u := by
  classical
  have he:(univ:Finset (Fin n)).val.map (leafRate m κ)=
      (univ:Finset (Fin n)).val.map (rateMatrix_hermitian m κ).eigenvalues:=by
    have hh:(Matrix.diagonal (leafRate m κ)).charpoly.roots=_:=
      (rateMatrix_hermitian m κ).roots_charpoly_eq_eigenvalues
    rw [Matrix.charpoly_diagonal,Polynomial.roots_prod] at hh
    · simpa only [Polynomial.roots_X_sub_C,Multiset.bind_singleton,RCLike.ofReal_real_eq_id,
        Function.id_comp] using hh
    · exact prod_ne_zero_iff.mpr (fun _ _=>Polynomial.X_sub_C_ne_zero _)
  have hc:=congrArg (fun s:Multiset ℝ=>(s.filter (fun a=>a ≤ u)).card) he
  simp only [Multiset.filter_map,Multiset.card_map] at hc
  exact hc.symm

lemma inverseMassMatrix_injective (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    Function.Injective (inverseMassMatrix m0 m).mulVec := by
  intro x y he
  have h:massInvSqrt m0 m (WithLp.toLp 2 x)=massInvSqrt m0 m (WithLp.toLp 2 y):=by
    apply PiLp.ext
    intro i
    exact congrFun ((inverseMassMatrix_action m0 m (WithLp.toLp 2 x)).symm.trans
      (he.trans (inverseMassMatrix_action m0 m (WithLp.toLp 2 y)))) i
  have hi:=Function.LeftInverse.injective (massSqrt_massInvSqrt m0 m h0 hm)
  exact congrArg WithLp.ofLp (hi h)

lemma starMatrix_posDef (m0:ℝ)(m κ:Fin n→ℝ)
    (h0:0 < m0)(hm:∀i,0 < m i)(hκ:∀i,0 < κ i) : (starMatrix m0 m κ).PosDef := by
  have hd:(rateMatrix m κ).PosDef:=posDef_diagonal_iff.mpr (fun i=>div_pos (hκ i) (hm i))
  simpa only [starMatrix,conjTranspose_eq_transpose_of_trivial] using
    hd.conjTranspose_mul_mul_same (inverseMassMatrix_injective m0 m h0 (fun i=>(hm i).le))

lemma starPositiveCount_eq_low (m0:ℝ)(m κ:Fin n→ℝ)
    (h0:0 < m0)(hm:∀i,0 < m i)(hκ:∀i,0 < κ i)(u:ℝ) :
    starPositiveCount m0 m κ u=starLowCount m0 m κ u := by
  unfold starPositiveCount starLowCount matrixLowCount
  congr 1
  apply filter_congr
  intro i _
  simp only [(starMatrix_posDef m0 m κ h0 hm hκ).eigenvalues_pos i,true_and]

/-- Exact inclusive positive-count version of source eq. (17.8), with the
constant zero mode genuinely quotiented out. Every retained vertex is counted,
including the empty leaf family n=0. No spectral comparison is a field. -/
theorem weighted_star_positive_count_bounds (m0:ℝ)(m κ:Fin n→ℝ)
    (h0:0 < m0)(hm:∀i,0 < m i)(hκ:∀i,0 < κ i)(u:ℝ)(hu:0 ≤ u) :
    literalRateCount m κ ((1-leafFraction m0 m)*u) ≤ starPositiveCount m0 m κ u ∧
      starPositiveCount m0 m κ u ≤ literalRateCount m κ u := by
  rw [starPositiveCount_eq_low m0 m κ h0 hm hκ u]
  have hr:0 < 1-leafFraction m0 m:=sub_pos.mpr (leafFraction_lt_one m0 m h0 (fun i=>(hm i).le))
  constructor
  · have h:=diagonalRateCount_le_starLowCount m0 m κ h0 hm ((1-leafFraction m0 m)*u)
      (mul_nonneg hr.le hu)
    rw [diagonalRateCount_eq_literal,mul_div_cancel_left₀ u hr.ne'] at h
    exact h
  · rw [←diagonalRateCount_eq_literal]
    exact starLowCount_le_diagonalRateCount m0 m κ h0 (fun i=>(hm i).le) u hu

lemma weighted_star_empty (m0:ℝ)(m κ:Fin 0→ℝ)(u:ℝ) :
    starPositiveCount m0 m κ u=0 ∧literalRateCount m κ u=0 := by
  simp only [starPositiveCount,literalRateCount,Finset.univ_eq_empty,filter_empty,card_empty,and_self]

lemma denormalize_normalize (m z:Fin n→ℝ)(hm:∀i,0 < m i) :
    denormalizeLeaves m (normalizeLeaves m z)=z := by
  funext i
  change Real.sqrt (m i)*z i/Real.sqrt (m i)=z i
  exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hm i)).ne'

/-- The constructed mass-isometric representative covers EVERY weighted
mean-zero vector on the complete root-plus-leaf star, not merely a selected
trial space. This is the actual constants-quotient identification. -/
theorem starRepresentative_exhausts_meanZero (m0:ℝ)(m:Fin n→ℝ)
    (h0:0 < m0)(hm:∀i,0 < m i)(a:Option (Fin n)→ℝ)
    (ha:m0*a none+∑i,m i*a (some i)=0) :
    ∃x:LeafSpace n,starRepresentative m0 m x=a := by
  let z:Fin n→ℝ:=fun i=>a (some i)-a none
  refine ⟨massSqrt m0 m (normalizeLeaves m z),?_⟩
  rw [starRepresentative,massInvSqrt_massSqrt m0 m h0 (fun i=>(hm i).le),
    denormalize_normalize m z hm]
  exact (meanZero_eq_centered m0 m a (totalMass_pos m0 m h0 (fun i=>(hm i).le)).ne' ha).symm

/-- The full-vertex representative is an actual linear map. Thus the mass and
energy identities and exhaustivity above identify the entire mean-zero
weighted graph space, rather than an arbitrary nonlinear norm parametrization. -/
def starRepresentativeLinear (m0:ℝ)(m:Fin n→ℝ) : LeafSpace n→ₗ[ℝ](Option (Fin n)→ℝ) where
  toFun:=starRepresentative m0 m
  map_add' x y:=by
    funext v
    cases v with
    | none =>
      simp only [starRepresentative,Pi.add_apply,centeredValue,denormalizeLeaves,map_add,PiLp.add_apply,add_div,
        leafMoment,mul_add,sum_add_distrib]
      ring
    | some i =>
      simp only [starRepresentative,Pi.add_apply,centeredValue,denormalizeLeaves,map_add,PiLp.add_apply,add_div,
        leafMoment,mul_add,sum_add_distrib]
      ring
  map_smul' c x:=by
    funext v
    cases v with
    | none =>
      simp only [starRepresentative,centeredValue,denormalizeLeaves,map_smul,PiLp.smul_apply,
        Pi.smul_apply,smul_eq_mul,leafMoment,RingHom.id_apply]
      simp_rw [mul_div_assoc,mul_left_comm (m _) c,←mul_sum]
      ring
    | some i =>
      simp only [starRepresentative,centeredValue,denormalizeLeaves,map_smul,PiLp.smul_apply,
        Pi.smul_apply,smul_eq_mul,leafMoment,RingHom.id_apply]
      simp_rw [mul_div_assoc,mul_left_comm (m _) c,←mul_sum]
      ring

/-- The full weighted star has exactly the constants as its zero-energy
space. The positive-count matrix is therefore the genuine quotient by that
one-dimensional zero mode, including n=0. -/
theorem starEnergy_zero_iff_constant (κ:Fin n→ℝ)(hκ:∀i,0 < κ i)(a:Option (Fin n)→ℝ) :
    starEnergy κ a=0 ↔ ∃c:ℝ,a=fun _=>c := by
  constructor
  · intro he
    refine ⟨a none,?_⟩
    funext v
    cases v with
    | none => rfl
    | some i =>
      have ht:κ i*(a (some i)-a none)^2=0:=
        (sum_eq_zero_iff_of_nonneg (fun j _=>mul_nonneg (hκ j).le (sq_nonneg _))).mp he i (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left (hκ i).ne'))
  · rintro ⟨c,rfl⟩
    simp only [starEnergy,sub_self,zero_pow (by decide:2≠0),mul_zero,sum_const_zero]

lemma matrixLowCount_sorted {A:Matrix (Fin n) (Fin n) ℝ}(hA:A.IsHermitian)(u:ℝ) :
    matrixLowCount A hA u=
      (univ.filter fun i:Fin (Fintype.card (Fin n))=>hA.eigenvalues₀ i ≤ u).card := by
  classical
  unfold matrixLowCount
  apply card_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
  intro i
  simp only [mem_filter,mem_univ,true_and]
  rfl

lemma sorted_eigenvalues_positive {A:Matrix (Fin n) (Fin n) ℝ}(hA:A.PosDef)
    (i:Fin (Fintype.card (Fin n))) : 0 < hA.isHermitian.eigenvalues₀ i := by
  let e:Fin (Fintype.card (Fin n))≃Fin n:=Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  have h:=hA.eigenvalues_pos (e i)
  simpa only [Matrix.IsHermitian.eigenvalues,e,Equiv.symm_apply_apply] using h

/-- Finite order-statistic consequence of genuine inclusive counts. -/
lemma antitone_le_of_inclusive_counts {N:ℕ}(a b:Fin N→ℝ)(ha:Antitone a)(hb:Antitone b)
    (hap:∀i,0 ≤ a i)
    (hc:∀u:ℝ,0 ≤ u→(univ.filter fun i=>a i ≤ u).card ≤ (univ.filter fun i=>b i ≤ u).card)
    (i:Fin N) : b i ≤ a i := by
  classical
  by_contra hn
  have hi:a i < b i:=lt_of_not_ge hn
  have hl:(Ici i).card ≤ (univ.filter fun j=>a j ≤ a i).card:=by
    apply card_le_card
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,ha (mem_Ici.mp hj)⟩
  have hr:(univ.filter fun j=>b j ≤ a i).card ≤ (Ioi i).card:=by
    apply card_le_card
    intro j hj
    have hjb: b j ≤ a i:=(mem_filter.mp hj).2
    apply mem_Ioi.mpr
    apply lt_of_not_ge
    intro hji
    exact (not_le_of_gt hi) ((hb hji).trans hjb)
  have h:=(hl.trans (hc (a i) (hap i))).trans hr
  rw [Fin.card_Ici,Fin.card_Ioi] at h
  have hiN:=i.isLt
  omega

/-- Literal ordered source estimate (17.8): d_j <= mu_j <= d_j/(1-rho).
The arrays are the genuine sorted finite Hermitian spectra. The diagonal
spectrum is proved above to be exactly the multiset of physical rates κ/m.
No zero mode is included, and the case n=0 is vacuous. -/
theorem weighted_star_ordered_rates (m0:ℝ)(m κ:Fin n→ℝ)
    (h0:0 < m0)(hm:∀i,0 < m i)(hκ:∀i,0 < κ i)
    (j:Fin (Fintype.card (Fin n))) :
    (rateMatrix_hermitian m κ).eigenvalues₀ j ≤ (starMatrix_hermitian m0 m κ).eigenvalues₀ j ∧
      (starMatrix_hermitian m0 m κ).eigenvalues₀ j ≤
        (rateMatrix_hermitian m κ).eigenvalues₀ j/(1-leafFraction m0 m) := by
  let d:=(rateMatrix_hermitian m κ).eigenvalues₀
  let mu:=(starMatrix_hermitian m0 m κ).eigenvalues₀
  have hdpos:∀i,0 < d i:=sorted_eigenvalues_positive
    (show (rateMatrix m κ).PosDef from posDef_diagonal_iff.mpr (fun i=>div_pos (hκ i) (hm i)))
  have hmupos:∀i,0 < mu i:=sorted_eigenvalues_positive (starMatrix_posDef m0 m κ h0 hm hκ)
  have hr:0 < 1-leafFraction m0 m:=sub_pos.mpr (leafFraction_lt_one m0 m h0 (fun i=>(hm i).le))
  constructor
  · apply antitone_le_of_inclusive_counts mu d (starMatrix_hermitian m0 m κ).eigenvalues₀_antitone
      (rateMatrix_hermitian m κ).eigenvalues₀_antitone (fun i=>(hmupos i).le) _ j
    intro u hu
    simpa only [starLowCount,diagonalRateCount,matrixLowCount_sorted] using
      starLowCount_le_diagonalRateCount m0 m κ h0 (fun i=>(hm i).le) u hu
  · apply antitone_le_of_inclusive_counts (fun i=>d i/(1-leafFraction m0 m)) mu
      (fun _ _ hij=>div_le_div_of_nonneg_right ((rateMatrix_hermitian m κ).eigenvalues₀_antitone hij) hr.le)
      (starMatrix_hermitian m0 m κ).eigenvalues₀_antitone
      (fun i=>(div_pos (hdpos i) hr).le) _ j
    intro u hu
    have h:=diagonalRateCount_le_starLowCount m0 m κ h0 hm ((1-leafFraction m0 m)*u) (mul_nonneg hr.le hu)
    rw [mul_div_cancel_left₀ u hr.ne'] at h
    simp only [diagonalRateCount,starLowCount,matrixLowCount_sorted] at h
    simpa only [div_le_iff₀ hr,mul_comm u] using h

end WP.V5.Spectral.SupercriticalStar
