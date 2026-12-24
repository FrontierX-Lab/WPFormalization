import Papers.WP.Proof.Spectral.RegularizedHeatSource.CompactRepetitions

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped BigOperators MatrixGroups UpperHalfPlane Topology ENNReal
namespace WP.V5.Stage1.RegularizedHeat
open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Task2.CoefficientsWindows WP.V5.Stage1.OrbitalGaussian

/-- The actual compactly supported complex heat orbital statistic, on the
finite physical repeated catalogue, with both source orientations. -/
def actualCompactHeatOrbital (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ≠⊤) (T : ℝ) (chi : ℝ→ℝ) (z : ℂ) : ℂ :=
  ∑p∈actualRepetitions Γ hf T,
    let ell : ℝ:=Classes.length Γ p.1
    let u : ℝ:=((p.2 : ℝ)+1)*ell
    ((ell*chi u : ℝ) : ℂ)*geodesicHeatKernel z u/(Real.sinh (u/2) : ℂ)

lemma full_orbital_heat_summable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ≠⊤) (z : ℂ) (hz : 0<z.re) :
    Summable (fun p : (Classes.Primitive Γ)×ℕ=>
      cutoffHeatRepetition (Classes.length Γ p.1) (fun _=>0) z p.2) := by
  classical
  let chi : ℝ→ℝ:=fun u=>if u≤2 then 1 else 0
  have hchi (u : ℝ) : 0≤chi u ∧ chi u≤1 := by dsimp [chi];split_ifs <;>norm_num
  have hone (u : ℝ) (_hu : 0≤u) (h : u≤2) : chi u=1 := by simp only [chi,ite_eq_left h]
  obtain ⟨C,c,_hC,_hc,h⟩:=actual_orbital_heat_gaussian_tail {z} isCompact_singleton
    (by intro w hw;simpa only [Set.mem_singleton_iff.mp hw] using hz)
  have ht:= (h Γ hf 2 (by norm_num) chi hchi hone z (by simp)).1
  let f : ((Classes.Primitive Γ)×ℕ)→ℂ:=fun p=>
    cutoffHeatRepetition (Classes.length Γ p.1) (fun _=>0) z p.2
  let tail : ((Classes.Primitive Γ)×ℕ)→ℂ:=fun p=>
    cutoffHeatRepetition (Classes.length Γ p.1) chi z p.2
  have hp : Summable (fun p=>f p-tail p) := by
    apply summable_of_ne_finset_zero (s:=actualRepetitions Γ hf 2)
    intro p hp
    have hn : ¬((p.2 : ℝ)+1)*Classes.length Γ p.1≤2 :=
      fun hh=>hp ((mem_actualRepetitions Γ hf 2 (by norm_num) p.1 p.2).mpr hh)
    simp only [f,tail,cutoffHeatRepetition,chi,ite_eq_right hn,sub_self]
  have he : f=(fun p=>(f p-tail p)+tail p) := by funext p;ring
  change Summable f
  rw [he]
  exact hp.add ht

lemma heat_orbital_cutoff_identity (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ]
    [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ≠⊤) (T : ℝ) (hT : 0≤T)
    (chi : ℝ→ℝ) (hout : ∀u : ℝ,T<u → chi u=0) (z : ℂ) (hz : 0<z.re)
    (ht : Summable (fun p : (Classes.Primitive Γ)×ℕ=>
      cutoffHeatRepetition (Classes.length Γ p.1) chi z p.2)) :
    actualHeatOrbitalTail Γ (fun _=>0) z-actualCompactHeatOrbital Γ hf T chi z=
      actualHeatOrbitalTail Γ chi z := by
  classical
  let f : ((Classes.Primitive Γ)×ℕ)→ℂ:=fun p=>
    cutoffHeatRepetition (Classes.length Γ p.1) (fun _=>0) z p.2
  let tail : ((Classes.Primitive Γ)×ℕ)→ℂ:=fun p=>
    cutoffHeatRepetition (Classes.length Γ p.1) chi z p.2
  let w : ((Classes.Primitive Γ)×ℕ)→ℂ:=fun p=>
    let ell : ℝ:=Classes.length Γ p.1
    let u : ℝ:=((p.2 : ℝ)+1)*ell
    ((ell*chi u : ℝ) : ℂ)*geodesicHeatKernel z u/(Real.sinh (u/2) : ℂ)
  have he (p : (Classes.Primitive Γ)×ℕ) : f p-tail p=w p := by
    dsimp [f,tail,w,cutoffHeatRepetition]
    push_cast
    ring
  have hs : (∑'p,w p)=actualCompactHeatOrbital Γ hf T chi z := by
    apply tsum_eq_sum
    intro p hp
    have hn : T<((p.2 : ℝ)+1)*Classes.length Γ p.1 :=
      lt_of_not_ge (fun hh=>hp ((mem_actualRepetitions Γ hf T hT p.1 p.2).mpr hh))
    simp only [w,hout _ hn,mul_zero,Complex.ofReal_zero,zero_mul,zero_div]
  have hf0:=full_orbital_heat_summable Γ hf z hz
  have ht0 : Summable tail := ht
  have hh : (∑'p,f p)-(∑'p,tail p)=actualCompactHeatOrbital Γ hf T chi z := by
    rw [←hf0.tsum_sub ht0]
    have hfun : (fun p=>f p-tail p)=w := funext he
    rw [hfun]
    exact hs
  change (∑'p,f p)-actualCompactHeatOrbital Γ hf T chi z=(∑'p,tail p)
  linear_combination hh

/-- The SAME actual full orbital heat is the length-cutoff extension,
uniformly on every compact complex-time set, without any systole bound. -/
theorem actual_heat_cutoff_extension (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀z∈K,0<z.re) :
    ∃C c : ℝ,0<C ∧ 0<c ∧ ∀(Γ : Subgroup SL(2, ℝ))
      [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ≠⊤)
      (B : ℝ),2≤B → ∀chi : ℝ→ℝ,(∀u : ℝ,0≤chi u ∧ chi u≤1) →
      (∀u : ℝ,0≤u → u≤B → chi u=1) → (∀u : ℝ,B+1<u → chi u=0) →
      sSup ((fun z=>‖actualHeatOrbitalTail Γ (fun _=>0) z-
        actualCompactHeatOrbital Γ hf (B+1) chi z‖) '' K)≤
          C*(OrbitSurface.area Γ univ).toReal*Real.exp (-c*B^2) := by
  obtain ⟨C,c,hC,hc,h⟩:=actual_orbital_heat_gaussian_tail K hK hKre
  refine ⟨C,c,hC,hc,?_⟩
  intro Γ _ _ hf B hB chi hchi hone hout
  have hb (z : ℂ) (hz : z∈K) : ‖actualHeatOrbitalTail Γ (fun _=>0) z-
      actualCompactHeatOrbital Γ hf (B+1) chi z‖≤
        C*(OrbitSurface.area Γ univ).toReal*Real.exp (-c*B^2) := by
    rw [heat_orbital_cutoff_identity Γ hf (B+1) (by linarith) chi hout z (hKre z hz)
      (h Γ hf B hB chi hchi hone z hz).1]
    exact (h Γ hf B hB chi hchi hone z hz).2
  rcases K.eq_empty_or_nonempty with he | hn
  · rw [he,Set.image_empty,Real.sSup_empty]
    positivity
  · apply csSup_le (hn.image _)
    rintro _ ⟨z,hz,rfl⟩
    exact hb z hz

/-- Actual uniform-on-compact convergence for every source-admissible family
of length cutoffs. No WP expectation or limiting orbital law is assumed. -/
theorem actual_heat_cutoff_tendsto (K : Set ℂ) (hK : IsCompact K)
    (hKre : ∀z∈K,0<z.re) (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ≠⊤)
    (chi : ℝ→ℝ→ℝ)
    (hchi : ∀B : ℝ,2≤B → ∀u : ℝ,0≤chi B u ∧ chi B u≤1)
    (hone : ∀B : ℝ,2≤B → ∀u : ℝ,0≤u → u≤B → chi B u=1)
    (hout : ∀B : ℝ,2≤B → ∀u : ℝ,B+1<u → chi B u=0) :
    Filter.Tendsto (fun B : ℝ=>sSup ((fun z=>‖actualHeatOrbitalTail Γ (fun _=>0) z-
      actualCompactHeatOrbital Γ hf (B+1) (chi B) z‖) '' K)) Filter.atTop (nhds 0) := by
  obtain ⟨C,c,_hC,hc,h⟩:=actual_heat_cutoff_extension K hK hKre
  have he : Filter.Tendsto (fun B : ℝ=>Real.exp (-c*B^2)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_const_mul_pow_atTop (by norm_num) (neg_neg_of_pos hc))
  have hm:=he.const_mul (C*(OrbitSurface.area Γ univ).toReal)
  rw [mul_zero] at hm
  apply squeeze_zero' ?_ ?_ hm
  · exact Filter.Eventually.of_forall (fun B=>Real.sSup_nonneg (by
      rintro _ ⟨z,_hz,rfl⟩
      exact norm_nonneg _))
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with B hB
    exact h Γ hf B hB (chi B) (hchi B hB) (hone B hB) (hout B hB)

end WP.V5.Stage1.RegularizedHeat
