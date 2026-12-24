import Papers.WP.Proof.Local.RootedOrbitLinear.Filter
import Papers.WP.Proof.Combinatorics.ProfileAggregate.Global

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
universe u v w z
namespace WP.V5.Stage1.RootedOrbitLinear
open Set WP.External WP.Critical WP.RandomGeometry WP.V5.Stage1.CarrierCount
open WP.V5.Stage1.RootedCutCover WP.V5.Stage1.ProfileCover
open scoped Classical ENNReal BigOperators
attribute [local instance] sourceOrbitFintype
variable (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)

/-- ONE constant before ALL ambient genera, cusp counts, original cut
classes and physical lengths. The finite template list comes from actual
eligible roots, not from an assumed bounded classifier or pool cardinality. -/
theorem actual_eligible_orbit_linear (r M : ℕ) (L0 a b N : ℝ)
    (hL0 : 0≤L0) (ha : 0<a) (hb : b<xCritical) (hN : 0<N) :
    ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∃ g0 : ℕ, ∀g n : ℕ,
      g0≤g → M+2≤n → K≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) →
      (n : ℝ)≤N*(g : ℝ) → primitiveSaddleX g n∈Icc a b →
      ∀x : Fin r→ℝ, (∀e,x e∈Icc (0 : ℝ) L0) →
        (∑'o : T.Orbit g n r,((eligibleRoots (T.cut o) M).card : ℝ≥0∞)*
          ENNReal.ofReal ((T.cut o).volumeProduct G x/cuspVolume G g n)) ≤
            ENNReal.ofReal (C*(g : ℝ)) := by
  classical
  have family (t : {t : RootTemplate r M // t.Valid}) :=
    WP.V5.Stage1.ProfileAggregate.actual_full_orbit_leading_bound P G H T t.val.skeleton
      t.property.1 {t.val.root} (Or.inl (Finset.card_singleton _))
      (by intro e;simpa only [Finset.mem_singleton] using t.property.2.1 e)
      t.val.genera t.val.cuspCounts (by
        intro i hi
        have hi0 : i=t.val.root := Finset.mem_singleton.mp hi
        subst i
        simpa only [RootTemplate.genera_root,RootTemplate.cuspCounts_root] using t.property.2.2.1)
      L0 hL0 a b N ha hb hN
  choose Cs Ks hCs hKs gs bounds using family
  let C : ℝ := 1+∑t : {t : RootTemplate r M // t.Valid},Cs t
  let K : ℝ := 1+∑t : {t : RootTemplate r M // t.Valid},Ks t
  let g0 : ℕ := 2+∑t : {t : RootTemplate r M // t.Valid},gs t
  have hC : 0<C := by
    have hh := Finset.sum_nonneg (fun t (_ : t∈Finset.univ) => (hCs t).le)
    dsimp only [C];linarith
  have hK : 0<K := by
    have hh := Finset.sum_nonneg (fun t (_ : t∈Finset.univ) => (hKs t).le)
    dsimp only [K];linarith
  refine ⟨C,K,hC,hK,g0,?_⟩
  intro g n hg hn hsize hng hsaddle x hx
  have hpoint (t : {t : RootTemplate r M // t.Valid}) :
      (∑'o : CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n),
        templateWeight T t
          (fun o => ENNReal.ofReal ((T.cut o).volumeProduct G x/cuspVolume G g n)) o) ≤
            ENNReal.ofReal (Cs t*(g : ℝ)) := by
    have hgt : gs t≤g := by
      have hh := Finset.single_le_sum (f:=fun t : {t : RootTemplate r M // t.Valid} =>gs t)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
      dsimp only [g0] at hg;omega
    have hkt : Ks t≤ min (2*(g : ℝ)-1) ((n-1 : ℕ) : ℝ) := by
      have hh := Finset.single_le_sum (fun t (_ : t∈Finset.univ) => (hKs t).le)
        (Finset.mem_univ t)
      have hle : Ks t≤K := by dsimp only [K];linarith
      exact hle.trans hsize
    have htcn : t.val.cuspCount≤n := by
      have hi := t.val.2.2.2.2.isLt
      change t.val.cuspCount<M+3 at hi
      omega
    have hcusp : (∑i∈({t.val.root} : Finset (Fin t.val.vertices)),t.val.cuspCounts i)≤n := by
      simpa only [Finset.sum_singleton,RootTemplate.cuspCounts_root] using htcn
    have hp := (bounds t g n Finset.univ hgt hcusp hkt hng hsaddle x hx).2
    rw [template_normalized_weight_eq_source]
    apply ENNReal.ofReal_le_ofReal
    simpa only [Finset.card_singleton,Nat.cast_one,zpow_one] using hp
  calc
    _ ≤ ∑'t : {t : RootTemplate r M // t.Valid},
        ∑'o : CutGraphOrbits.Orbits T t.val.skeleton (g:=g) (n:=n),
          templateWeight T t
            (fun o => ENNReal.ofReal ((T.cut o).volumeProduct G x/cuspVolume G g n)) o :=
      eligible_card_weight_le_template_sum T M _
    _ ≤ ∑'t : {t : RootTemplate r M // t.Valid},ENNReal.ofReal (Cs t*(g : ℝ)) :=
      ENNReal.tsum_le_tsum hpoint
    _ = ENNReal.ofReal ((∑t : {t : RootTemplate r M // t.Valid},Cs t)*(g : ℝ)) := by
      rw [tsum_fintype,←ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (hCs t).le (Nat.cast_nonneg g)),
        Finset.sum_mul]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg g)
      dsimp only [C];linarith

end WP.V5.Stage1.RootedOrbitLinear
