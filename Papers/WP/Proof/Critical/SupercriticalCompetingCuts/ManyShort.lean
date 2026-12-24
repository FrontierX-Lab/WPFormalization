import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Nonseparating
import Papers.WP.Proof.RandomGeometry.PrimitiveNonseparatingRare

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical WP.RandomGeometry

lemma half_indices_short {r : ℕ} (x : Fin r → ℝ) (hx : ∀i,0 ≤ x i)
    (L : ℝ) (hL : 0 < L) (hSum : (∑i,x i) ≤ L*(r:ℝ)/2) :
    (r:ℝ)/2 ≤ ((Finset.univ.filter (fun i => x i ≤ L)).card:ℝ) := by
  let s := Finset.univ.filter (fun i => x i ≤ L)
  let t := Finset.univ \ s
  have hcount : s.card+t.card=r := by
    have hs : s ⊆ Finset.univ := Finset.subset_univ _
    have hh := Finset.card_sdiff_add_card_eq_card hs
    simpa only [Finset.card_univ,Fintype.card_fin,add_comm] using hh
  have hLong : L*(t.card:ℝ) ≤ ∑i∈t,x i := by
    calc
      _ = ∑_i∈t,L := by simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ∉ s := (Finset.mem_sdiff.mp hi).2
        have hgt : L < x i := by simpa only [s,Finset.mem_filter,Finset.mem_univ,true_and,not_le] using hin
        exact hgt.le
  have hTotal : ∑i∈t,x i ≤ ∑i,x i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hx i)
  have hc : (s.card:ℝ)+(t.card:ℝ)=(r:ℝ) := by exact_mod_cast hcount
  change (r:ℝ)/2 ≤ (s.card:ℝ)
  nlinarith

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  (RG : MulticurveRestrictionGeometry G H T)

include RG in
/-- Every genuine large-r two-side boundary produces at least g/4 actual
SHORT nonseparating geodesics. Physical lengths and actual injectivity are
retained; no point count or stochastic statement is supplied as a premise. -/
theorem large_twoSide_nonseparating_count {g n r : ℕ} (M u : ℝ) (hM : 0 < M) (hu : 0 < u)
    (hr : 2 ≤ r) (hRank : (g:ℝ)/2 < r) (o : T.Orbit g n r) (hD : TwoSide (T.cut o))
    (X : G.Moduli g n (fun _ => 0)) (f : Fin r → H.Primitive g n X)
    (hf : T.orbitMem o X f)
    (hLength : (∑i,H.length (f i)) ≤ Real.pi*(M+2)*u*(g:ℝ)) :
    ENNReal.ofReal ((g:ℝ)/4) ≤
      primitiveNonseparatingWindowSum T X (4*Real.pi*(M+2)*u) := by
  let L : ℝ := 4*Real.pi*(M+2)*u
  have hL : 0 < L := by dsimp [L];positivity
  let s := Finset.univ.filter (fun i : Fin r => H.length (f i) ≤ L)
  have hsum : (∑i,H.length (f i)) ≤ L*(r:ℝ)/2 := by
    apply hLength.trans
    dsimp [L]
    nlinarith [mul_lt_mul_of_pos_left hRank (by positivity : 0 < 2*Real.pi*(M+2)*u)]
  have hs : (r:ℝ)/2 ≤ (s.card:ℝ) :=
    half_indices_short (fun i => H.length (f i)) (fun i => (H.length_pos _).le) L hL hsum
  let B := {γ : H.Primitive g n X // H.length γ ≤ L ∧ IsNonseparating T γ}
  have : Finite B := Finite.of_injective
    (fun γ : B => (⟨γ.val,(H.mem_shortPrimitive X L γ.val).mpr γ.property.1⟩ :
      {γ : H.Primitive g n X // γ ∈ H.shortPrimitive X L})) (by
        intro a b hab
        exact Subtype.ext (congrArg (fun q :
          {γ : H.Primitive g n X // γ ∈ H.shortPrimitive X L} => q.val) hab))
  let E : s → B := fun i => ⟨f i.val,(Finset.mem_filter.mp i.property).2,
    twoSide_curve_nonseparating T RG o hD hr X f hf i.val⟩
  have hE : Function.Injective E := by
    intro a b hab
    apply Subtype.ext
    exact T.orbit_injective o X f hf (congrArg Subtype.val hab)
  have hcard : s.card ≤ Nat.card B := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      Nat.card_le_card_of_injective E hE
  rw [primitiveNonseparatingWindowSum_eq_card T X L hL.le]
  have hc : (s.card:ℝ) ≤ (Nat.card B:ℝ) := by exact_mod_cast hcard
  calc
    _ ≤ ENNReal.ofReal (Nat.card B:ℝ) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by simp [B]

end WP.V5.CompetingCuts
